//! GKR pieces of the wrap verifier: the generated calldata decoder, which writes the decoded GKR
//! image (the GKR proof in its uncompressed calldata layout) into memory, and the rewrite of every
//! other GKR calldata access into a read of that image. The `(b, c)` pairs of the factored rounds
//! stay in calldata; the round functions read them through `cd_load`.

use cs::gkr_compiler::GKRCircuitArtifact;
use field::Proth120;
use prover::merkle_trees::keccak256_hash_leafs::KECCAK256_MERKLE_DIGEST_BYTES as DIGEST_BYTES;

use super::{preimage::PreimageLayout, Lit, NUM_REGISTERS};
use crate::encoding::{fe_run_len, ts_run_len, Geometry};

/// Memory address of the decoded GKR image, as the Yul expression the rewritten readers use.
pub(crate) const IMAGE_PTR: &str = "IMAGE_PTR()";

/// Image bytes a factored-round run of `(b, c)` pairs occupies: one word, the run's calldata bit
/// offset.
pub(crate) const FACTORED_ROUND_SLOT_BYTES: usize = 32;

/// GKR output lines (5 output types × [read/num, write/den]).
pub(crate) const GKR_OUTPUTS: usize = 10;

/// Bytes of a PoW nonce in the calldata and in the image (`POW_NONCE_BYTES` in gkr.sol).
pub(crate) const POW_NONCE_BYTES: usize = 8;

/// The decoder's layout: every run of the calldata's GKR section in stream order with its
/// destination in the decoded GKR image.
pub(crate) struct GkrDecoder {
    pub yul: String,
    pub preimage: PreimageLayout,
    /// Length of the decoded GKR image (`__TEMPLATE_GKR_IMAGE_BYTES`).
    pub image_bytes: Lit,
    /// Length of the calldata's GKR section (`__TEMPLATE_GKR_CALLDATA_BYTES`): the WHIR stream
    /// starts here.
    pub calldata_bytes: Lit,
    /// Calldata byte offset of the last byte in the packed timestamp run.
    pub timestamp_pad_byte_offset: Lit,
    /// Sumcheck rounds of every factored-round run, in stream order: the run holds one `(b, c)`
    /// pair per round. The generator checks it against the round counts of the sumcheck.
    pub factored_round_counts: Vec<usize>,
    /// The other `__TEMPLATE_*` constants that the decoder reads: calldata offsets and counts
    /// of the stream that no constant of the GKR or WHIR half already names.
    pub constants: Vec<(&'static str, Lit)>,
}

/// `calldataload(x)` → `mload(x)`, `calldatacopy(d, x, n)` → `mcopy(d, x, n)`: the wrap
/// verifier's GKR stream cursor starts at [`IMAGE_PTR`], and the few absolute-offset readers add
/// [`IMAGE_PTR`] themselves. Panics on any other calldata opcode.
pub(crate) fn calldata_reads_to_image_reads(src: &str) -> String {
    fn close(src: &str, open: usize) -> usize {
        let mut depth = 0usize;
        for (i, ch) in src[open..].char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        return open + i;
                    }
                }
                _ => {}
            }
        }
        panic!("unbalanced parentheses after byte {open}");
    }
    fn top_level_commas(args: &str) -> Vec<usize> {
        let mut depth = 0usize;
        args.char_indices()
            .filter_map(|(i, ch)| {
                match ch {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    ',' if depth == 0 => return Some(i),
                    _ => {}
                }
                None
            })
            .collect()
    }
    let mut out = String::with_capacity(src.len() + src.len() / 8);
    let mut rest = src;
    let is_ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    while let Some(at) = rest.find("calldata") {
        out.push_str(&rest[..at]);
        let tail = &rest[at..];
        if out.chars().next_back().is_some_and(is_ident) {
            // inside a longer identifier
            out.push_str("calldata");
            rest = &tail["calldata".len()..];
        } else if let Some(op) = ["calldataload", "calldatacopy"]
            .into_iter()
            .find(|op| tail.starts_with(&format!("{op}(")))
        {
            let open = op.len();
            let end = close(tail, open);
            let args = calldata_reads_to_image_reads(&tail[open + 1..end]);
            if op == "calldataload" {
                out.push_str(&format!("mload({})", args.trim()));
            } else {
                let commas = top_level_commas(&args);
                assert_eq!(commas.len(), 2, "calldatacopy takes three arguments");
                let (dst, off, len) = (
                    &args[..commas[0]],
                    &args[commas[0] + 1..commas[1]],
                    &args[commas[1] + 1..],
                );
                out.push_str(&format!(
                    "mcopy({}, {}, {})",
                    dst.trim(),
                    off.trim(),
                    len.trim()
                ));
            }
            rest = &tail[end + 1..];
        } else {
            // identifiers and comments that merely mention calldata
            let word_end = tail.find(|c: char| !is_ident(c)).unwrap_or(tail.len());
            let word = &tail[..word_end];
            assert!(
                !matches!(word, "calldataload" | "calldatacopy" | "calldatasize"),
                "unexpected calldata access `{word}`"
            );
            out.push_str(word);
            rest = &tail[word_end..];
        }
    }
    out.push_str(rest);
    out
}

/// The decoder for `circuit` under `params`: `decode_calldata(pcWord)` checks the GKR section's length
/// and every run's zero padding and writes the decoded GKR image at [`IMAGE_PTR`]: the preimage,
/// the nonces and every run's lanes; a factored-round run leaves only its bit offset in its
/// single image slot. gkr_init checks output lanes; gkr_dr_final checks LSB lines;
/// sumcheck_circuit_layer{i} checks at-point lanes; factored_round checks `(b, c)` pairs.
pub(crate) fn gkr_decoder(
    circuit: &GKRCircuitArtifact<Proth120>,
    params: &Geometry,
    top_bits: &[u32],
    layer_claim_counts: &[usize],
) -> GkrDecoder {
    let num_top_bits = top_bits.len();
    assert!(
        4 * num_top_bits <= 32,
        "the pinned top bits must fit one image word"
    );
    let cap = params.cap();
    let db = DIGEST_BYTES;
    let t = params.trace_log2;
    let e = params.explicit_output_log2;
    let num_mem = circuit.memory_layout.total_width;
    let num_wit = circuit.witness_layout.total_width;
    let num_setup = circuit.generic_lookup_tables_width;

    // Preimage lengths in the image and in the calldata: decode_calldata rebuilds the preimage
    // first; the rest of the GKR section is runs and raw bytes.
    let preimage = PreimageLayout::new(num_top_bits, cap, db);
    let preimage_in_image = preimage.total.value as usize;
    let preimage_in_calldata =
        4 * NUM_REGISTERS + ts_run_len(NUM_REGISTERS + 1) + preimage.wire_cap_bytes.value as usize;
    // Static walk of the stream (the runtime walk in decode_calldata must end at the same
    // offsets).
    let widths: Vec<usize> = (0..circuit.layers.len())
        .rev()
        .map(|l| {
            if l > 0 {
                circuit.layers[l]
                    .intermediate_layer_width
                    .expect("inner layer width")
            } else {
                num_mem + num_wit + num_setup
            }
        })
        .collect();
    assert!(widths.iter().all(|w| *w < 1 << 16) && widths.len() <= 16);
    // The decoder names the widths by the constants of the GKR half: the at-point lanes of
    // layer l > 0 are the claims that layer l - 1 batches (`__TEMPLATE_GKR_LAYER_{l-1}_CLAIMS`),
    // and layer 0 has the base columns. Run `i` of the stream is layer `layers - 1 - i`.
    let layers = widths.len();
    assert_eq!(layer_claim_counts.len(), layers);
    let run_lanes: Vec<String> = (0..layers)
        .map(|run| {
            let layer = layers - 1 - run;
            if layer > 0 {
                assert_eq!(
                    widths[run],
                    layer_claim_counts[layer - 1],
                    "layer {layer} width differs from the claims of the layer below"
                );
                format!("__TEMPLATE_GKR_LAYER_{}_CLAIMS", layer - 1)
            } else {
                "add(__TEMPLATE_WHIR_NUM_MEMWIT, __TEMPLATE_WHIR_NUM_SETUP)".to_owned()
            }
        })
        .collect();
    // one 256-bit word, run i in bits [16i, 16i + 16): an expression of constants only
    let mut run_lanes_word = String::new();
    for (run, lanes) in run_lanes.iter().enumerate() {
        let term = if run == 0 {
            lanes.clone()
        } else {
            format!("shl({}, {lanes})", 16 * run)
        };
        let indent = "                ";
        if run + 1 < layers {
            run_lanes_word.push_str(&format!("{indent}or({term},\n"));
        } else {
            run_lanes_word.push_str(&format!("{indent}{term}{}", ")".repeat(layers - 1)));
        }
    }
    // (element count, is a factored-round run): a factored-round run of k (b, c) pairs keeps one
    // image slot (its bit offset); an FE run keeps its lanes, two per word.
    let mut runs: Vec<(usize, bool)> = vec![(GKR_OUTPUTS << e, false)];
    for k in e..t {
        runs.push((2 * k, true));
        runs.push((2 * GKR_OUTPUTS, false));
    }
    for w in &widths {
        runs.push((2 * t, true));
        runs.push((*w, false));
    }
    // Both lengths are generated constants, spelled by their parts: the preimage, the external
    // PoW nonce, all the runs, the WHIR batching PoW nonce.
    let lit = |v: usize| Lit::num(v as u128);
    let nonce = lit(POW_NONCE_BYTES);
    let runs_in_calldata: usize = runs.iter().map(|(n, _)| fe_run_len(*n)).sum();
    let runs_in_image: usize = runs
        .iter()
        .map(|&(n, factored)| {
            if factored {
                FACTORED_ROUND_SLOT_BYTES
            } else {
                (n >> 1) * 32 + 16 * (n & 1)
            }
        })
        .sum();
    // wire preimage: the register values, the packed timestamps, the wire cap
    let timestamps_offset = lit(4).mul(&lit(NUM_REGISTERS));
    let memory_cap_offset = timestamps_offset.add(&lit(ts_run_len(NUM_REGISTERS + 1)));
    let wire_preimage = memory_cap_offset.add(&preimage.wire_cap_bytes);
    assert_eq!(wire_preimage.value as usize, preimage_in_calldata);
    let calldata_bytes = wire_preimage
        .add(&nonce)
        .add(&lit(runs_in_calldata))
        .add(&nonce);
    let image_bytes = preimage
        .total
        .add(&nonce)
        .add(&lit(runs_in_image))
        .add(&nonce);
    assert_eq!(
        image_bytes.value as usize,
        preimage_in_image + POW_NONCE_BYTES + runs_in_image + POW_NONCE_BYTES
    );
    // decode_run handles an odd element count only if some FE run has one.
    let odd_runs = runs.iter().any(|&(n, factored)| !factored && n & 1 == 1);
    let odd_tail = if odd_runs {
        "            // Low bit n&1 selects an odd tail; 133=256-123 aligns its single field.
            if and(n, 1) {
                mstore(dst, shl(128, and(shr(sub(133, and(bit, 7)), calldataload(add(cd, shr(3, bit)))), FE_MASK)))
            }
"
    } else {
        ""
    };
    let body = format!(
        "            // The runs follow the wire preimage (register u32s, packed timestamps, wire cap).
            // Decode the output-evaluation lanes, then one factored-round run and the lanes of
            // its boundary (two per output polynomial) per dimension-reduction layer.
            let cd := __TEMPLATE_CD_PREIMAGE_BYTES
            let image := __TEMPLATE_GKR_INIT_PREIMAGE_BYTES
            calldatacopy(add({IMAGE_PTR}, image), cd, POW_NONCE_BYTES) // external PoW nonce
            cd, image := decode_next_run(add(cd, POW_NONCE_BYTES), add(image, POW_NONCE_BYTES), __TEMPLATE_GKR_OUTPUT_EVAL_LANES)
            for {{ let k := __TEMPLATE_GKR_OUTPUT_LOG2 }} lt(k, __TEMPLATE_GKR_CIRCUIT_LAYER_ROUNDS) {{ k := add(k, 1) }} {{
                cd, image := record_factored_run(cd, image, k)
                cd, image := decode_next_run(cd, image, __TEMPLATE_GKR_BOUNDARY_LANES)
            }}
            // The circuit layers, top first: a factored-round run, then the at-point lanes.
            for {{ let l := 0 }} lt(l, __TEMPLATE_GKR_CIRCUIT_LAYERS) {{ l := add(l, 1) }} {{
                cd, image := record_factored_run(cd, image, __TEMPLATE_GKR_CIRCUIT_LAYER_ROUNDS)
                cd, image := decode_next_run(cd, image, circuit_layer_lanes(l))
            }}
            calldatacopy(add({IMAGE_PTR}, image), cd, POW_NONCE_BYTES) // WHIR batching PoW nonce
            // Include the trailing nonce: both walks end exactly at the generated lengths.
            if iszero(and(eq(add(cd, POW_NONCE_BYTES), __TEMPLATE_GKR_CALLDATA_BYTES), eq(add(image, POW_NONCE_BYTES), __TEMPLATE_GKR_IMAGE_BYTES))) {{ revert(0, 0) }}
"
    );

    // the packed timestamps end right before the memory cap
    let timestamp_pad_byte_offset = memory_cap_offset.sub(&lit(1));
    // The pinned top bits as preimage LE u32s, left-aligned in one word: top bit i is a byte
    // (the generator checks it), the lowest one of the u32 at word bytes [4i, 4i + 4), which is
    // a left shift by 248 - 32i bits. An expression of constants only.
    let top_word = (0..num_top_bits)
        .map(|i| {
            format!(
                "shl({}, __TEMPLATE_INITS_TEARDOWNS_TOP_BITS_{i})",
                248 - 32 * i
            )
        })
        .reduce(|acc, term| format!("or({acc}, {term})"))
        .expect("at least one inits/teardowns set");
    let ts_pad = (8 - (38 * (NUM_REGISTERS + 1)) % 8) % 8;
    let constants = vec![
        ("__TEMPLATE_CD_TIMESTAMPS_OFFSET", timestamps_offset),
        ("__TEMPLATE_CD_MEMORY_CAP_OFFSET", memory_cap_offset),
        ("__TEMPLATE_CD_PREIMAGE_BYTES", wire_preimage),
        (
            "__TEMPLATE_CD_TIMESTAMP_PAD_MASK",
            Lit::pow2(ts_pad as u128).sub(&lit(1)),
        ),
        (
            "__TEMPLATE_GKR_OUTPUT_EVAL_LANES",
            lit(GKR_OUTPUTS).mul(&Lit::pow2(e as u128)),
        ),
        (
            "__TEMPLATE_GKR_BOUNDARY_LANES",
            lit(2).mul(&lit(GKR_OUTPUTS)),
        ),
        ("__TEMPLATE_GKR_CIRCUIT_LAYERS", lit(layers)),
    ];
    let layer_checks = (0..circuit.layers.len())
        .map(|i| format!("sumcheck_circuit_layer{i}"))
        .collect::<Vec<_>>()
        .chunks(2)
        .map(|names| format!("        // {}\n", names.join(", ")))
        .collect::<String>();
    let yul = format!(
        "
        // ── Calldata decoder: the GKR half's only calldata reader. Writes the decoded GKR image
        // at IMAGE_PTR(); the GKR half reads that image at image offsets, the WHIR half reads its
        // stream from calldata after the GKR section.
        // FE-run(n) at cd: element j = bits [123j, 123j + 123) MSB-first, the pad bits of the last
        // byte zero. Elements 2i, 2i + 1 lie in the word loaded at byte bit >> 3 (bit & 7 ≤ 7,
        // 7 + 246 ≤ 256) and go to the two u128 lanes at dst + 32i. No range check here: the
        // gkr_init checks output lanes, gkr_dr_final checks LSB lines, and
        // The following functions check at-point lanes < P:
{layer_checks}        function fe_pair_lanes(x) -> w {{
            w := or(shl(128, and(shr(FE_BITS, x), FE_MASK)), and(x, FE_MASK))
        }}
        function decode_run(cd, n, dst) {{
            // Copies the lanes only: the caller (decode_next_run) checks the run's pad bits.
            // Four pairs = 984 bits = 123 bytes (8 fields); shr(3,n) counts 8-field blocks.
            // Pair k starts at byte floor(246*k/8): 0/30/61/92; align by 10-(246*k & 7): 10/4/6/8.
            // Destination offsets 0/32/64/96 hold four packed pairs; advance by 128 bytes.
            for {{ let end := add(cd, mul(123, shr(3, n))) }} lt(cd, end) {{ cd := add(cd, 123) }} {{
                mstore(dst, fe_pair_lanes(shr(10, calldataload(cd))))
                mstore(add(dst, 32), fe_pair_lanes(shr(4, calldataload(add(cd, 30)))))
                mstore(add(dst, 64), fe_pair_lanes(shr(6, calldataload(add(cd, 61)))))
                mstore(add(dst, 96), fe_pair_lanes(shr(8, calldataload(add(cd, 92)))))
                dst := add(dst, 128)
            }}
            // Remainder: (n/2)&3 pairs after the 8-field blocks; shift 1 divides by 2,
            // mask 3 takes modulo 4, and each packed pair occupies 246 bits.
            let bit := 0
            for {{ let end := mul(246, and(shr(1, n), 3)) }} lt(bit, end) {{ bit := add(bit, 246) }} {{
                mstore(dst, fe_pair_lanes(shr(sub(10, and(bit, 7)), calldataload(add(cd, shr(3, bit))))))
                dst := add(dst, 32)
            }}
{odd_tail}        }}
        // decode_run over the run at (cd, image): the next calldata and image offsets.
        // run_end gives the run's byte end and checks that its pad bits are zero, as it does
        // for every other run; shl(4,n) allocates n * 16-byte u128 lanes.
        function decode_next_run(cd, image, n) -> next_cd, next_image {{
            decode_run(cd, n, add({IMAGE_PTR}, image))
            next_cd := run_end(cd, n)
            next_image := add(image, shl(4, n))
        }}
        // Factored-round run of k (b, c) pairs: the round functions read the pairs from calldata
        // (cd_load); factored_round checks both < P. The image slot holds cd * 8 (shl(3, cd));
        // shl(1, k) counts two fields per round. The
        // decoder shares run_end and cd_digest with the WHIR half (whir.sol).
        function record_factored_run(cd, image, k) -> next_cd, next_image {{
            mstore(add({IMAGE_PTR}, image), shl(3, cd))
            next_cd := run_end(cd, shl(1, k))
            next_image := add(image, __TEMPLATE_FACTORED_ROUND_SLOT_BYTES)
        }}
        // At-point lanes of the run of circuit layer l, top layer first: the claims that the
        // layer below batches, and the base columns for layer 0. The counts are packed as
        // 16-bit descriptors, run l in bits [16l, 16l + 16); 0xffff selects one.
        function circuit_layer_lanes(l) -> n {{
            n := and(shr(mul(16, l),
{run_lanes_word}), 0xffff)
        }}
        function cd_load(off) -> w {{
            w := calldataload(off)
        }}
        // A 19-bit limb as 4 LE u32 bytes, left-aligned: byte shifts 248/240/232 = 256-8/16/24;
        // 0xff selects one byte, and shifts 8/16 select the next source bytes.
        function limb19_le(x) -> w {{
            w := or(or(shl(248, and(x, 0xff)), shl(240, and(shr(8, x), 0xff))), shl(232, shr(16, x)))
        }}
        // TS-run pair i: bits [38i, 38i + 38) = low19 | high19; 218 = 256-38.
        // Masks 0x3fffffffff/0x7ffff select 38/19 bits; bit&7 and bit>>3 address a byte.
        function cd_timestamp(i) -> lo, hi {{
            let bit := mul(38, i)
            let x := and(shr(sub(218, and(bit, 7)), calldataload(add(__TEMPLATE_CD_TIMESTAMPS_OFFSET, shr(3, bit)))), 0x3fffffffff)
            lo := shr(19, x)
            hi := and(x, 0x7ffff)
        }}
        // Byte-reverse each u32 lane of a 32-byte word (BE digest words to preimage LE words):
        // alternating ff00/00ff masks swap bytes via shifts 8, then ffff0000/0000ffff swap
        // 16-bit halves via shifts 16, independently within each 4-byte lane.
        function bswap32x8(w) -> r {{
            r := or(shr(8, and(w, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)),
                    shl(8, and(w, 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff)))
            r := or(shr(16, and(r, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000)),
                    shl(16, and(r, 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff)))
        }}
        function decode_calldata(pcWord) {{
            // Build the transcript preimage hashed by transcript_init, field by field.
            // Registers (value, ts_low, ts_high) are 4-byte LE u32s at byte offsets 0/4/8.
            // The constructor left-aligns the LE final PC; setup cap comes from the setup data contract.
            for {{ let i := 0 }} lt(i, NUM_REGISTERS) {{ i := add(i, 1) }} {{
                let dst := add({IMAGE_PTR}, mul(PREIMAGE_REGISTER_STRIDE, i))
                calldatacopy(dst, mul(4, i), 4)
                let lo, hi := cd_timestamp(i)
                mstore(add(dst, 4), limb19_le(lo))
                mstore(add(dst, 8), limb19_le(hi))
            }}
            {{
                let lo, hi := cd_timestamp(NUM_REGISTERS)
                mstore(add({IMAGE_PTR}, __TEMPLATE_PREIMAGE_FINAL_PC_OFFSET), pcWord)
                mstore(add({IMAGE_PTR}, __TEMPLATE_PREIMAGE_TIMESTAMP_LOW_OFFSET), limb19_le(lo))
                mstore(add({IMAGE_PTR}, __TEMPLATE_PREIMAGE_TIMESTAMP_HIGH_OFFSET), limb19_le(hi))
            }}
            // The packed timestamps end before a byte boundary. The unused low bits of
            // their last byte belong to no timestamp and must be zero for canonical calldata.
            if and(byte(0, calldataload(__TEMPLATE_CD_TIMESTAMP_PAD_BYTE_OFFSET)), __TEMPLATE_CD_TIMESTAMP_PAD_MASK) {{ revert(0, 0) }}
            // pinned inits/teardowns top bits (the setup cap below overwrites the rest of the word)
            mstore(add({IMAGE_PTR}, __TEMPLATE_PREIMAGE_TOP_BITS_OFFSET), {top_word})
            extcodecopy(mload(SETUP_ADDRESS_PTR), add({IMAGE_PTR}, __TEMPLATE_PREIMAGE_SETUP_CAP_OFFSET), __TEMPLATE_SETUP_CAP_CODE_OFFSET, __TEMPLATE_PREIMAGE_CAP_BYTES)
            // memory cap: one wire digest per cap entry, as preimage LE words and as the WHIR
            // half's BE base-oracle cap
            for {{ let i := 0 }} lt(i, __TEMPLATE_WHIR_CAP) {{ i := add(i, 1) }} {{
                let d := cd_digest(add(__TEMPLATE_CD_MEMORY_CAP_OFFSET, mul(__TEMPLATE_DIGEST_BYTES, i)))
                mstore(add({IMAGE_PTR}, add(__TEMPLATE_PREIMAGE_MEMORY_CAP_OFFSET, mul(32, i))), bswap32x8(d))
                mstore(add(__TEMPLATE_WHIR_BCAP0_PTR, mul(32, i)), d)
            }}
{body}        }}
"
    );
    let factored_round_counts = runs
        .iter()
        .filter(|&&(_, factored)| factored)
        .map(|&(n, _)| n / 2)
        .collect();
    GkrDecoder {
        yul,
        preimage,
        image_bytes,
        calldata_bytes,
        timestamp_pad_byte_offset,
        factored_round_counts,
        constants,
    }
}
