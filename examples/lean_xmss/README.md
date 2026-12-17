# leanXMSS verification example

`guest/` verifies a batch of leanXMSS signatures on RISC-V. The verification is a port of
`lean_xmss::verify` from [leanVM](https://github.com/leanEthereum/leanVM) at
`1dc254984ed1ec6e8256bced8fe210871df777e2` (the leanXMSS specification, Keccak-256, one XMSS tree
of height 32 over WOTS+C keys with `w = 4`, `v = 80` and target sum 160). Keccak-256 runs on the
Keccak-f1600 delegation, 126 permutations per signature.

`input_gen/` is a host tool that builds input files and prints the outputs the guest must
produce. It signs with leanVM's own `lean_xmss` and decides the expected result of every signature
with leanVM's `verify`, so a run that matches the printed outputs agrees with the reference
implementation.

## Input and output

Input words (hex, eight digits a word): the signature count `n`, then `n` records of
`pk (40 bytes) | message (40) | signature (2264)`, four bytes a word, little-endian. The
signature is leanVM's `LeanXmssSignature::to_bytes`: the leaf index (4 bytes, little-endian),
then the specification's signature.

Output registers:

- x10: the number of valid signatures,
- x11: `n`,
- x12..x17: the first 24 bytes of `Keccak-256(pk_0 | message_0 | ok_0 | ...)` as little-endian
  words, `ok_i` a little-endian 32-bit word, 1 if signature `i` verified and 0 otherwise.

An invalid signature does not stop the guest; it is counted and committed as `ok = 0`.

## Inputs

`inputs/` holds:

| file | signatures | valid |
| --- | --- | --- |
| `kat.txt` | the specification's known answer | 1 of 1 |
| `kat_rejects.txt` | the known answer, then its 11 reject cases | 1 of 12 |
| `batch_16.txt` | fresh signatures, 4 corrupted | 12 of 16 |
| `batch_100.txt` | fresh signatures | 100 of 100 |
| `batch_240.txt` | fresh signatures | 240 of 240 |

Regenerate them, or make other batches, with `input_gen` (it prints the `--expected-results`
for each file):

```bash
cd input_gen && cargo build --release && cd ..
G=input_gen/target/release/lean_xmss_input_gen
$G kat <leanVM>/crates/lean_xmss/tests/lean_xmss inputs
$G batch <count> <corrupted> <seed> inputs/batch_<count>.txt
```

A batch signs each message with its own pruned key (one leaf index, chosen at random), which
`verify` treats like the specification's full key.

The batch files above came from `batch 16 4 1`, `batch 100 0 2` and `batch 240 0 3`; the timing
batches below from `batch 821 0 821` and `batch 1950 0 1950`.

## Batch size

Measured on the full-unsigned machine (`cli prove --target base`). One valid signature takes about
61.9k cycles and 126 Keccak-f1600 permutations of 361 delegation calls each (121 column parity,
120 theta-rho, 120 chi5). The output commitment adds about 0.6 permutations per signature. The
guest makes no other delegation calls and uses no mul/div or subword instructions.
Rows per signature are the difference between the 240- and 100-signature runs divided by 140.

| circuit | capacity (rows) | rows per signature | full at |
| --- | --- | --- | --- |
| Keccak column parity | 2^22 | 15.3k | ~274 |
| Keccak theta-rho, chi5 | 2^22 | 15.2k | ~276 |
| `add_sub_lui_auipc_mop` | 2^24 | 48.1k | ~349 |
| `load_store_word_only` | 2^24 | 7.49k | ~2239 |
| `shift_binary` | 2^24 | 5.49k | ~3054 |
| `jump_branch_slt` | 2^24 | 0.86k | ~19524 |
| `load_store_subword_only` | 2^24 | 0 | — |

The delegation calls account for about 45.7k of the `add_sub_lui_auipc_mop` rows.
Up to about 2200 valid signatures, only that family and the Keccak circuits need multiple
instances. Batch sizes just below a multiple of ~274 avoid almost empty Keccak instances.

Base-layer proving time is the mean of two runs of `cli prove --target base --backend gpu`
on one RTX PRO 6000 Blackwell, using the logged `base` stage. Throughput uses the unrounded mean.

| signatures | circuit instances | base | signatures/s |
| --- | --- | --- | --- |
| 240 | 8 | 1.19 s | 202 |
| 821 | 16 | 2.19 s | 375 |
| 1950 | 34 | 4.28 s | 455 |

At 1950 signatures the byte-wise guest (132.4k cycles per signature) needed 43 instances
(5.46 s). The first word-based guest (85.6k cycles) needed 37 (4.66 s). Streaming the
signature, inlining single-block hashes and comparing roots as words saved one instance
each in the word, add/sub and subword families at that batch size.

## Run and prove (from the repository root)

```bash
cargo run --release -p cli -- run \
  --bin examples/lean_xmss/guest/app.bin \
  --input-file examples/lean_xmss/inputs/kat_rejects.txt \
  --expected-results 1,12,2840225053,1977153250,2743032880,1256822778,3784137367,1088517262

cargo run --release -p cli --features gpu -- prove \
  --bin examples/lean_xmss/guest/app.bin \
  --input-file examples/lean_xmss/inputs/batch_16.txt \
  --backend gpu \
  --output-dir output \
  --output-file lean_xmss_16.json

cargo run --release -p cli -- verify \
  --proof output/lean_xmss_16.json \
  --bin examples/lean_xmss/guest/app.bin
```

## CPU backend memory

Proving 240 signatures on the CPU backend (`--backend cpu --target base`, 48 threads) peaks at
75.3 GiB resident with the default `--ram-size 1gib`; the base stage takes about 113 s. The prover
keeps two copies of the guest RAM, each three times the RAM size, 6 GiB in all at 1 GiB. The guest
is linked for 32 MiB of RAM (`riscv_common`'s `ram_32mb_no_heap`), so pass `--ram-size 32mib`: the
copies then take 0.19 GiB, and the peak was 69.1 GiB at the same proving time.

```bash
cargo run --release -p cli -- prove \
  --bin examples/lean_xmss/guest/app.bin \
  --input-file examples/lean_xmss/inputs/batch_240.txt \
  --backend cpu \
  --target base \
  --ram-size 32mib \
  --output-dir output \
  --output-file lean_xmss_240_base.json
```

## Rebuilding the guest

Run `dump_bin.sh` in `guest/` after changing its source. It needs
[cargo-binutils](https://crates.io/crates/cargo-binutils/).
