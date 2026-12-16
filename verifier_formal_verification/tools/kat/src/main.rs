//! Known answers for `lean/spec/Protocol/Checks/`: each function runs the pinned crates (this repository at
//! `av_gkr_compiler@8c24e61e9`) on the inputs the Lean check uses and prints what the check expects.
//! Run: `cargo run --offline` in this directory; `cargo run --offline -- expected` prints instead the Lean file of
//! `lean/spec/Machine/Checks.lean`'s expected outputs (`expected.rs`).
mod expected;
use field::baby_bear::base::BabyBearField as B;
use field::baby_bear::ext4::BabyBearExt4 as E4;
use field::{Field, FieldExtension, PrimeField, Proth120};
use full_statement_verifier::recursion_chain::{compute_end_params, RecursionChain};
use transcript::{Blake2sTranscript, Keccak256Seed, Keccak256Transcript, Seed, Transcript, TranscriptState};
use verifier_common::prover::definitions::{
    produce_initial_permutation_product_separate_contributions, GKRExternalChallenges,
};
type T = Blake2sTranscript<true>;
type K = Keccak256Transcript;

fn e4(v: [u32; 4]) -> E4 {
    <E4 as FieldExtension<B>>::from_coeffs(v.map(B::from_u32_with_reduction))
}
fn show(e: &E4) -> [u32; 4] {
    <E4 as FieldExtension<B>>::into_coeffs(*e).map(|c| c.to_u32())
}
fn hx(s: &[u32]) -> String {
    s.iter().map(|w| format!("0x{:08x}", w)).collect::<Vec<_>>().join(", ")
}
fn kx(s: &Keccak256Seed) -> String {
    s.0.iter().map(|b| format!("0x{:02x}", b)).collect::<Vec<_>>().join(", ")
}
/// `verify_pow` panics on a failed proof of work: `None` then.
fn try_pow<S: Copy + std::panic::UnwindSafe>(seed: S, f: impl FnOnce(&mut S) + std::panic::UnwindSafe) -> Option<S> {
    std::panic::catch_unwind(move || {
        let mut s = seed;
        f(&mut s);
        s
    })
    .ok()
}
/// The seed `init(0, 1, …, 19)`: the start of the BabyBear transcript checks.
fn sa() -> Seed {
    T::commit_initial(&(0..20).collect::<Vec<u32>>())
}
const A: [u32; 4] = [1, 2, 3, 4];
const BV: [u32; 4] = [5, 2013265920, 7, 123456789];

/// `Checks/BabyBear.lean`: Montgomery words, `E4` arithmetic.
fn babybear_field() {
    for w in [1u32, 0x78000001, 0xffffffff] {
        println!("ofMont 0x{:08x} = {}", w, B::from_raw_repr_with_reduction(w).to_u32());
    }
    println!("toMont 1 = 0x{:08x}", B::from_u32_with_reduction(1).as_u32_raw_repr_reduced());
    let (a, b) = (e4(A), e4(BV));
    let (mut m, mut s, mut d) = (a, a, a);
    m.mul_assign(&b);
    s.add_assign(&b);
    d.sub_assign(&b);
    println!("a*b = {:?}, a+b = {:?}, a-b = {:?}", show(&m), show(&s), show(&d));
}

/// `Checks/BabyBear.lean`: the Blake2s transcript.
fn babybear_transcript() {
    let sa = sa();
    println!("init 0..20 = [{}]", hx(&sa.0));
    for m in [&[0xdeadbeef, 1, 2][..], &[]] {
        let mut s = sa;
        T::commit_with_seed(&mut s, m);
        println!("absorbWords sa {:?} = [{}]", m, hx(&s.0));
    }
    let mut s = sa;
    <T as Transcript<B, E4>>::commit_extension_field_elements(&mut s, &[e4(A), e4(BV)]);
    println!("absorb sa [a, b] = [{}]", hx(&s.0));
    let mut s = sa;
    let mut out = [E4::ZERO; 3];
    <T as Transcript<B, E4>>::draw_random_field_elements(&mut s, &mut out);
    println!("draw 3 sa = {:?}, seed [{}]", out.iter().map(show).collect::<Vec<_>>(), hx(&s.0));
    // a draw of at most 8 words leaves the seed, so the next draw reads the same words
    let mut s = sa;
    for k in 0..2 {
        let mut out = [E4::ZERO; 2];
        <T as Transcript<B, E4>>::draw_random_field_elements(&mut s, &mut out);
        println!("draw 2 sa (draw {k}) = {:?}, seed [{}]", out.iter().map(show).collect::<Vec<_>>(), hx(&s.0));
    }
}

/// `Checks/BabyBear.lean`: proofs of work and the challenges after them, as the verifier draws them
/// (`TranscriptState::iterator`, skipping the PoW word: `prover/src/definitions/mod.rs:306-334`).
fn babybear_pow() {
    let sa = sa();
    for (bits, nonce) in [(0u32, 0u64), (8, 1064), (8, 0)] {
        match try_pow(sa, move |s| T::verify_pow(s, nonce, bits)) {
            None => println!("powDraw {bits} {nonce} 1 sa = none"),
            Some(h) => {
                let mut st = TranscriptState::<true>::new(h);
                let x = {
                    let mut it = st.iterator();
                    let _ = it.next();
                    [0; 4].map(|_| B::from_raw_repr_with_reduction(it.next().unwrap()).to_u32())
                };
                println!("powDraw {bits} {nonce} 1 sa = {:?}, seed [{}]", x, hx(&st.into_seed().0));
            }
        }
    }
    // two challenges after skipping one word, from `sa` itself: the words cross into the second digest
    let mut st = TranscriptState::<true>::new(sa);
    let x = {
        let mut it = st.iterator();
        let _ = it.next();
        [0; 8].map(|_| B::from_raw_repr_with_reduction(it.next().unwrap()).to_u32())
    };
    println!("drawSkip 1 2 sa = {:?}, seed [{}]", x, hx(&st.into_seed().0));
    // Algorithm 1a, step 4
    let ec = GKRExternalChallenges::<B, E4>::draw_from_blake_transcript_seed(sa, 8, 1064);
    println!(
        "r_mem (draw_from_blake_transcript_seed sa 8 1064) = {:?}, eta {:?}",
        ec.permutation_argument_linearization_challenges.iter().map(show).collect::<Vec<_>>(),
        show(&ec.permutation_argument_additive_part)
    );
}

/// `Checks/BabyBear.lean`: Algorithm 8's boundary products. Register `j > 0` holds `0x10001·j + 0xabcd0000·(j mod 2)`,
/// last written at `(1000 + j, j mod 3)`, x31 at `(2^32 - 1, 1)`; the PC `0x1234abcd` at `(77, 1)`.
fn alg8() {
    let mut regs = [(0u32, (0u32, 0u32)); 32];
    for j in 1..32u32 {
        regs[j as usize] = (0x10001u32.wrapping_mul(j).wrapping_add(0xabcd0000u32.wrapping_mul(j % 2)), (1000 + j, j % 3));
    }
    regs[31].1 .0 = 0xffffffff;
    let ch = GKRExternalChallenges::<B, E4> {
        permutation_argument_linearization_challenges: core::array::from_fn(|i| {
            e4([i as u32 + 1, 10 * i as u32, 7, 2013265920 - i as u32])
        }),
        permutation_argument_additive_part: e4([5, 6, 7, 8]),
        _marker: core::marker::PhantomData,
    };
    let initial_ts = verifier_common::cs::definitions::split_timestamp(4);
    let (rd, wr) =
        produce_initial_permutation_product_separate_contributions(&regs, 0, initial_ts, 0x1234abcd, (77, 1), &ch);
    println!("Final (read) product = {:?}, Initial (write) product = {:?}", show(&rd), show(&wr));
}

/// `Checks/BabyBear.lean`: Algorithm 9, by the prover-side mirror of the verifier's chain (`recursion_chain.rs`).
fn alg9() {
    let caps: [[u32; 8]; 3] = [[1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16], [0xffffffff; 8]];
    let ep = compute_end_params::<true>(0x12340, caps.iter().map(|c| c.as_slice()));
    println!("endParams = [{}]", hx(&ep));
    println!("base: h = [{}]", hx(&RecursionChain::<true>::begin(&ep).hash()));
    let pre: [u32; 16] = core::array::from_fn(|i| 100 + i as u32);
    let mut c = RecursionChain::<true>::resume(pre);
    println!("hPrev = H(100..116) = [{}]", hx(&c.hash()));
    c.extend(&ep);
    println!("continuation, other program: h = [{}]", hx(&c.hash()));
    let pre: [u32; 16] = core::array::from_fn(|i| if i < 8 { 200 + i as u32 } else { ep[i - 8] });
    let mut c = RecursionChain::<true>::resume(pre);
    println!("hPrev2 = H(200..208 ‖ endParams) = [{}]", hx(&c.hash()));
    c.extend(&ep);
    println!("continuation, same program: h = [{}]", hx(&c.hash()));
}

/// `Checks/Proth120.lean`: Keccak256 of whole words.
fn keccak_init() {
    println!("init [] = [{}]", kx(&K::commit_initial_u32(&[])));
    println!("init 0..34 = [{}]", kx(&K::commit_initial_u32(&(0..34).collect::<Vec<u32>>())));
}

/// `Checks/Proth120Absorb.lean`: absorbing into the seed `[7; 32]`.
fn keccak_absorb() {
    let mut s = Keccak256Seed([7; 32]);
    <K as Transcript<Proth120, Proth120>>::commit_u32_with_seed(&mut s, &[1, 0xdeadbeef]);
    println!("absorbWords [1, deadbeef] = [{}]", kx(&s));
    let q = Proth120::ORDER;
    let mut s = Keccak256Seed([7; 32]);
    let els = [Proth120::new(1), Proth120::new(q - 1), Proth120::new(1 << 120)];
    <K as Transcript<Proth120, Proth120>>::commit_extension_field_elements(&mut s, &els);
    println!("absorb [1, q-1, 2^120] = [{}]", kx(&s));
}

/// `Checks/Proth120Draw.lean`: drawing from the seed `[7; 32]`.
fn keccak_draw() {
    let mut s = Keccak256Seed([7; 32]);
    let mut out = [Proth120::new(0); 2];
    <K as Transcript<Proth120, Proth120>>::draw_random_field_elements(&mut s, &mut out);
    println!("draw 2 = {:?}, seed [{}]", out.map(|x| x.to_u128()), kx(&s));
}

/// `Checks/Proth120Pow.lean`: proofs of work on the seed `[7; 32]` at 14 and 15 bits (not whole bytes), then one
/// challenge drawn after the passing one.
fn keccak_pow() {
    for (bits, nonce) in [(14u32, 16u64), (15, 16)] {
        match try_pow(Keccak256Seed([7; 32]), move |s| <K as Transcript<Proth120, Proth120>>::verify_pow(s, nonce, bits)) {
            None => println!("powDraw {bits} {nonce} 1 = none"),
            Some(mut h) => {
                let mut out = [Proth120::new(0); 1];
                <K as Transcript<Proth120, Proth120>>::draw_random_field_elements(&mut h, &mut out);
                println!("powDraw {bits} {nonce} 1 = {:?}, seed [{}]", out.map(|x| x.to_u128()), kx(&h));
            }
        }
    }
}

/// `Checks/Terminal.lean`: Algorithm 1b, step 1-2 on the recorded L1 wrap calldata
/// (`verifier_evm/debug_data/l1_wrap/single_tx_calldata.hex`) against its proof bundle (`fixtures/chains/
/// pessimistic_conjecture/l1.json.zlib`): the decoded final state, the transcript preimage
/// (`verifier_evm::commit_seed_preimage`), the seed and the memory/lookup PoW.
fn terminal() {
    type Proof = verifier_evm::seed::Proof;
    #[derive(serde::Deserialize)]
    struct Bundle {
        proof: Proof,
        operation_mode: prover::gkr::prover::OperationMode,
    }
    #[derive(serde::Deserialize)]
    struct Artifact {
        l1: Bundle,
    }
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../..");
    let hex = std::fs::read_to_string(format!("{root}/verifier_evm/debug_data/l1_wrap/single_tx_calldata.hex")).unwrap();
    let hex = hex.trim().trim_start_matches("0x");
    let cd: Vec<u8> = (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
    println!("calldata[0..493] = 0x{}", cd[..493].iter().map(|b| format!("{b:02x}")).collect::<String>());
    let art: Artifact = proof_fixtures::read_file(proof_fixtures::chain_artifact("pessimistic_conjecture", "l1"));
    let (proof, mode) = (art.l1.proof, art.l1.operation_mode);
    let prover::gkr::prover::OperationMode::SingleChunk { external_challenges_pow_bits, register_final_state, final_pc, final_timestamp } = &mode else {
        panic!("not a single chunk")
    };
    println!("pow bits = {external_challenges_pow_bits}, final pc = 0x{final_pc:08x}, final ts = {:?}", cs::definitions::split_timestamp(*final_timestamp));
    let regs: Vec<_> = register_final_state.iter().map(|r| (r.value, cs::definitions::split_timestamp(r.last_access_timestamp))).collect();
    println!("registers = {regs:?}");
    let circuit: verifier_evm::seed::Circuit = serde_json::from_reader(std::fs::File::open(format!(
        "{root}/circuit_defs/unrolled_circuits/unified_reduced_machine_proth120/generated/layout.json"
    )).unwrap()).unwrap();
    let pre = verifier_evm::commit_seed_preimage(&circuit, &proof, &mode);
    let words: Vec<u32> = pre.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    println!("preimage ({} words) = [{}]", words.len(), hx(&words));
    let seed = K::commit_initial_u32(&words);
    println!("seed = [{}]", kx(&seed));
    let nonce = u64::from_be_bytes(cd[485..493].try_into().unwrap());
    let ok = try_pow(seed, move |s| <K as Transcript<Proth120, Proth120>>::verify_pow(s, nonce, *external_challenges_pow_bits)).is_some();
    println!("nonce = 0x{nonce:016x}, PoW at {external_challenges_pow_bits} bits passes: {ok}");
    let m = verifier_evm::verified_mark(&mode);
    println!("verified_mark = 0x{}", m.to_bytes().iter().map(|b| format!("{b:02x}")).collect::<String>());
}

fn main() {
    std::panic::set_hook(Box::new(|_| {})); // failed proofs of work panic by design
    if std::env::args().nth(1).as_deref() == Some("expected") {
        return expected::print_lean(); // the VM's rejections panic by design
    }
    babybear_field();
    babybear_transcript();
    babybear_pow();
    alg8();
    alg9();
    keccak_init();
    keccak_absorb();
    keccak_draw();
    keccak_pow();
    terminal();
}
