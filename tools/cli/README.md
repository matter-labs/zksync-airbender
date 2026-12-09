# CLI Tool

`cli` generates and verifies program proof artifacts, and runs binaries through the transpiler VM.

## Build

The default build includes CPU proving and verification.

```bash
cargo build -p cli
```

Off x86-64, including on Apple Silicon and Linux ARM, CPU proving uses the
transpiler VM for simulation. macOS CI exercises the CLI build, Fibonacci
execution, native verification, and CPU simulation and replay.

On a CUDA platform, enable GPU proving with the `gpu` feature.

```bash
cargo build -p cli --features gpu
```

Deterministic proof-of-work is enabled by default. Disable it for GPU timing
runs while keeping the other default features:

```bash
cargo build --release -p cli --no-default-features \
  --features gpu,verifier_common/proof_utils
```

Proving and verification load the full-statement verifier programs
(`tools/gkr_verifier/full_statement_verifiers`) at run time: from `FSV_DIR` if set,
else from the checkout the binary was built from. To run the binary elsewhere (CI
artifacts, Docker images), build it with `embedded_fsv`, which compiles all of them
(both soundness modes) into it and adds about 51 MB to its size. With the feature
`FSV_DIR` is ignored and only the embedded programs are used; after rebuilding a
program, recompiling picks it up:

```bash
cargo build --release -p cli --features embedded_fsv
```

## Commands

- `prove`
- `prove-batch`
- `continue-proof`
- `verify`
- `trusted-params`
- `l1-chain-hashes`
- `run`

## Program Input Files

- `--bin <path>` is required for `prove` and `run`.
- `--text <path>` is optional. If omitted, `.text` is derived from `--bin`.

## Prove

Base layer proof on CPU:

```bash
cargo run --release -p cli -- prove \
  --bin examples/basic_fibonacci/app.bin \
  --target base \
  --backend cpu \
  --output-dir output \
  --output-file proof.json
```

Recursion-unified proof on CPU (`recursion-unified` is the default target):

```bash
cargo run --release -p cli -- prove \
  --bin examples/basic_fibonacci/app.bin \
  --backend cpu \
  --output-dir output \
  --output-file proof.json
```

Base layer proof on GPU:

```bash
cargo run --release -p cli --features gpu -- prove \
  --bin examples/basic_fibonacci/app.bin \
  --target base \
  --backend gpu \
  --output-dir output \
  --output-file proof.json
```

## Verify

```bash
cargo run --release -p cli -- \
  verify \
  --proof output/proof.json \
  --bin examples/basic_fibonacci/app.bin
```

Verification checks:

- security level compatibility (`artifact.security_level` vs the compiled security level),
- program hash binding (`program_bin_keccak`, `program_text_keccak`),
- agreement of `chain_end_params` with the trusted layer history and of the
  recursion chain digest and state with the proof's authenticated output,
- proof validity in the selected layer.

## Continue Proof

Use staged proving when you want to keep the base proof artifact, validate it,
and only then continue into recursion:

```bash
cargo run --release -p cli -- prove \
  --bin examples/basic_fibonacci/app.bin \
  --target base \
  --output-dir output \
  --output-file base.json

cargo run --release -p cli -- verify \
  --proof output/base.json \
  --bin examples/basic_fibonacci/app.bin

cargo run --release -p cli -- continue-proof \
  --proof output/base.json \
  --bin examples/basic_fibonacci/app.bin \
  --target recursion-unified \
  --output-dir output \
  --output-file recursion_unified.json

cargo run --release -p cli -- verify \
  --proof output/recursion_unified.json \
  --bin examples/basic_fibonacci/app.bin
```

## Soundness Mode

Select the soundness mode at runtime. `prove`, `prove-batch`, `continue-proof`,
`trusted-params` and `verify` take
`--soundness-mode pessimistic-conjecture|ethproofs-soundcalc` (default
`pessimistic-conjecture`). Artifacts record their mode; `continue-proof` and `verify`
refuse an artifact recorded in another mode and use that mode's own verifier guests.
Compression and the L1 wrap support both modes.

## L1 Compression Checkpoint

`--target compression` continues a `recursion-unified` proof with a compression chain.
The pipeline selects the compression schedule for the artifact's soundness mode.

Artifacts use schema 6. The optional `l1` bundle is serialized only when present, so
an artifact without it has no `l1` field. The `compression` artifact is the input of
the L1 wrap.

Producer commands and fixture inputs are in the
[fixture README](../../fixtures/README.md).

```bash
cargo run --release -p cli -- continue-proof \
  --proof output/recursion_unified.json \
  --bin examples/basic_fibonacci/app.bin \
  --target compression \
  --output-dir output \
  --output-file compression.json

cargo run --release -p cli -- verify \
  --proof output/compression.json \
  --bin examples/basic_fibonacci/app.bin
```

### Zero-knowledge exit

`--zk-compression-exit` (on `prove`, `prove-batch` and `continue-proof`) proves the
repeatable compression guest in its build that ends with the zero-knowledge masking
sequence (`riscv_common::zk_masking`), on fresh randomness of the operating system for
every proof. The first compression layer and the L1 wrap guest keep the plain exit. The
flag needs a target with compression and a soundness mode that has such a guest (today
`ethproofs-soundcalc` only).

The sequence writes anywhere in the memory that the inits and teardowns of the proven
trace cover: 64 MiB for the 2^23 trace (2^23 rows, 2 sets per row, 4 bytes per word). The
guest itself stays in the low 32 MiB, the range of the first set; the stores above it are
what masks the second set. Guest RAM has to hold all 64 MiB, so of the `--ram-size`
presets only `32mib` is rejected.

The artifact records the choice as `compression_exit` (absent for the plain exit), so
`verify` needs no flag; continuing a `compression` artifact needs the same flag it was
made with. The recursion chain of such a proof differs from the plain one, because the
compression guest is a different program. `trusted-params --zk-compression-exit` writes
the records for these proofs, and `l1-chain-hashes --zk-compression-exit` prints their L1
chain hashes.

## L1 Proof

`--target l1` continues a `compression` checkpoint (or runs through it) and
proves the compression verifier's execution as one Proth120 packed unified proof
with Keccak commitments, the proof shape the EVM verifier consumes. The
artifact (schema 6) keeps the BabyBear compression sidecar and adds the `l1` bundle
(proof and operation-mode data).

```bash
cargo run --release -p cli -- continue-proof \
  --proof output/compression.json \
  --bin examples/basic_fibonacci/app.bin \
  --target l1 \
  --backend cpu \
  --output-dir output \
  --output-file l1.json

# The GPU backend produces the same bundle.
cargo run --release -p cli --features gpu -- continue-proof \
  --proof output/compression.json \
  --bin examples/basic_fibonacci/app.bin \
  --target l1 \
  --backend gpu \
  --output-dir output \
  --output-file l1.json

cargo run --release -p cli -- verify \
  --proof output/l1.json \
  --bin examples/basic_fibonacci/app.bin
```

There is no native verifier for the Proth120 proof: `verify` on an L1 artifact
checks the compression sidecar, the recursion chain and the bundle's operation mode,
and says that the Proth proof was not verified.

## Trusted Params

`trusted-params` writes the trusted verification parameters of one program and soundness
mode through `--target` (default `recursion-unified`); `--backend cpu|gpu` selects
how setup caps are computed. Compression records are available in both modes;
the L1 wrap has no trusted record. `verify --trusted-params <file>` uses these
records instead of recomputing setups.

## L1 Chain Hashes

A proof's recursion chain hash commits to its program and to the recursion program at every
position of the chain (the diagram in `full_statement_verifier/src/lib.rs`), with zeros for the
positions the chain does not reach. It does not commit to how many proofs a position has: the
repeated unrolled layers, unified recursion rounds and compression proofs are counted in the
chain state (registers x26..x29), which the L1 verifier checks on its own (the positions
reached, the number of compression proofs, at most 16 recursion layers). A base run
takes zero, one, or at least two unrolled recursion layers, depending on its cycle count, and
only that decides which positions are recorded, so each program has three chain hashes per
proof target and soundness mode. An L1 verifier pins the three of every program it accepts.
`l1-chain-hashes` derives them from the program and the checked-in full-statement verifier
programs, without proving:

```bash
cargo run --release -p cli -- l1-chain-hashes \
  --bin examples/basic_fibonacci/app.bin \
  --soundness-mode ethproofs-soundcalc --json | jq .
```

It walks the chain the pipeline produces up to the L1 wrap for every number of unrolled
layers, from zero until the L1 verifier of the mode rejects the chain (up to 11 unrolled
layers with one unified recursion round), checks that every chain ends
in a state that verifier accepts, and prints each distinct chain hash once, labelled by the
unrolled layers of its runs.

- `--bin`/`--text` or `--elf` select the program, as for `prove`.
- `--target l1` (default) prints the chain an L1 proof reports. The wrap verifies the last
  compression proof and outputs its chain, unextended, in registers x18..x25.
- `--target recursion-unified` prints the chain of a final unified-layer proof, the value a
  program that verifies such proofs accepts (`output[8..16]` of the unified verifier).
- `--zk-compression-exit` prints the L1 chains of the proofs made with that flag (see
  [Zero-knowledge exit](#zero-knowledge-exit)): the masking build of the repeatable compression
  guest is a different program, so the three hashes differ from the plain ones. Without the
  flag the hashes are those of the plain exit. It needs `--target l1` and a soundness mode that
  has the masking guest (`ethproofs-soundcalc`); the unified chain ends before compression and
  is the same for both exits.
- `--json` prints a JSON object, `chain_hashes` keyed by unrolled layers (`"0"`, `"1"`, `"2+"`),
  and `compression_exit`: `"Plain"` or `"ZkMasking"`, as the artifact names it, or `null` for
  `--target recursion-unified`.

Each hash is printed as a 0x-prefixed bytes32: the eight words, each little-endian, in register
order. This is how the EVM verifier returns `auxInput` and how L1 compares it. The result is
the only output on stdout; progress and timing lines go to stderr.

## Prove Batch

```bash
cargo run --release -p cli -- prove-batch \
  --bin examples/basic_fibonacci/app.bin \
  --input-file input/a.hex \
  --input-file input/b.hex \
  --input-type hex \
  --output-dir output
```

## Run

```bash
cargo run --release -p cli -- run --bin examples/basic_fibonacci/app.bin --expected-results 144
```

`run` machine options:

- `full-unsigned` (default)
- `reduced`

## Input Data

`prove` and `run` support:

- `--input-file <path>`
- `--input-type hex|prover-input-json`
- `--input-rpc <url>`

## Proof Artifact Format

`prove`, `prove-batch` and `continue-proof` write a schema 6 artifact as compact JSON without a
trailing newline. An output filename ending in `.zlib` uses zlib-compressed JSON.
`verify` and `continue-proof` select the decoder by the input filename's extension
and reject artifacts with any other schema version. Regenerate older artifacts.
A malformed compressed artifact fails decoding without a JSON fallback.

Schema 6 replaces the top-level `chain_hash` and `chain_preimage` fields with
the `chain` object.

The stored fields include:

- `schema_version`
- `security_level`
- `soundness_mode`
- `target`
- `batch_id`
- `cycles`
- `program_cycles` (cycles of the base layer, the program's own count)
- `program_bin_keccak`
- `program_text_keccak`
- `proof_counts`
- `chain_end_params` (ordered layer end parameters, starting with the base layer)
- `chain` (the base and per-position end parameters, counters, and milestones
  after this artifact's layer, used by `continue-proof`)
- `compression_exit` (only when the compression guest has the masking exit)
- `proof` (`ProgramProof`)

Proving timings remain available in logs and the batch summary; they are not
stored in proof artifacts.

`RECURSION_UNROLLED_LAYERS=N` makes a recursion invocation prove exactly `N`
additional unrolled layers, bypassing the cost model, switch threshold and
monotonic-decrease check. A present value must parse as a `usize`. When unset,
the existing threshold policy applies. Bridge and final rounds are unchanged.
