# zksync-airbender-fv

PoC: verify the *exact* RV32IM bytes that rustc emits for small Airbender-style Rust programs against succinct
Lean specs.

**Two checks:**
- `./audit-verify.sh` — the audit: generates the Sail model, checks that the Lean images are the committed binaries,
  then runs `lake comparator`, which checks that every claim of the spec (25) is proven (Lean's kernel and four external
  kernels). About 25 min; the first run also installs the Sail compiler (12 min). Needs opam, z3, cmake and jq. To trust
  the result a reader reads that script, `lean/comparator/DumpImage.lean`, `lean/comparator/config.json`,
  `lean/comparator/Challenge.lean`, `lean/spec/` and the build's settings (`lean/lakefile.toml`, `lean/lean-toolchain`),
  and nothing else.
- `./dev-build.sh` — the fast everyday check, which predicts the audit: rebuilds both binaries, checks the Lean
  copies and every generated file, builds the spec, all proofs and the fast rules of `lean/dev/` in one `lake build`,
  runs the tests (`lake test`) and checks the module budget. Not audited.

**Needs:** elan (Lean), rustup (cargo), python3 and git. On a fresh clone `dev-build.sh` also generates the Sail model
(step 1 of `audit-verify.sh`; the model is not committed), which needs z3, opam, cmake and jq. The first run is long
(it installs the Sail compiler, generates the model, compiles the Mathlib modules we import, checks every proof);
later runs redo only what changed. `dev-build.sh` prints the time of each step at the end.

**Known limitation:** the rebuilt demo binaries equal the committed ones only in some checkout folders. cargo's crate
ids include the absolute path of the repository's crates the demo uses (`riscv_common`, `blake2s_u32`), and the order
of a few functions in the binary follows those ids; in another folder `dev-build.sh` can stop at step 1 with different
bytes of the same size. The proofs are about the committed bytes and are not affected.

The guest is built twice (`demo/build.sh`): `demo/build/app_mop.bin` (cargo features `mop`: BabyBear ops via Airbender's
field opcodes `mop.rr.N`, and `delegation`: Blake2s by seven calls of the round-function delegation, CSR `0x7c7` —
as the real verifier) and `demo/build/app.bin` (the same ops and Blake2s in plain Rust, trusting no opcode or
delegation).
Both compute a Mersenne31 polynomial, a BabyBear Ext4 polynomial (Horner) and a Blake2s compression (the verifier's
`blake2s_u32`, 7 rounds) of their input, five words read from Airbender's non-determinism source (CSR `0x7c0`);
then a Fiat–Shamir check: the digest is the transcript seed, the challenge `z` its first four words, and the prover's
claim `v = poly4 z` (four more words from the non-determinism source) is checked — a wrong claim fails the run; then
a Merkle path from the digest to a root (root, depth ≤ 32, and per level a side word and a sibling, all from the
input; the verifier's two-to-one Blake2s hash) — a wrong root fails the run.

## Layout
- `lean/spec/` — what a human reads (below): `Machine` (our RV32 machine and the program's spec),
  `Machine.SailAgreement` (our machine = the official Sail model; the only part that needs the generated Sail model),
  `Protocol`, `Fields`.
- `lean/proof/` — everything else, kernel-checked, not meant to be read (`Proof.*`), and its generators (`proof/gen/`).
- `lean/comparator/` — the audit's three files: `config.json` (the theorems checked, the axioms allowed, the
  kernels), `Challenge.lean` (the rule that states every claim of the spec as a theorem without a proof),
  `Solution.lean` (the proofs, not read) and `DumpImage.lean` (writes an image's bytes back out, for the audit).
- `lean/test/` — test vectors, not audited: 26 known answers, most of them from Airbender's Rust, for the hand-written
  spec, each stated (`Test/Machine/`, `Test/Fields/`, `Test/Protocol/`) and proven by evaluation in the kernel
  (`Test/Proof/`). `lake test` builds them, and fails if one is not proven (`Test.lean`); `lake build` and the audit
  do not.
- `lean/dev/` — development tooling, not audited: the fast rules of `dev-build.sh` (`LakeRules/`), the module
  budget, and the tests of the rules.
- `lean/generated/` — generated data: `verifier-binaries/` (the images as Lean), `expected-outputs/` (data of the tests:
  the known answers of `test/Test/Machine/Checks.lean`, printed by `tools/kat` from Airbender's Rust); not committed:
  `SailRV32/` (the Sail model, as the Sail compiler writes it) and `sail-riscv/` (the official release it is generated
  from).
- `demo/` — the guest; `tools/` — the Sail model's config and pins (`tools/sail/`) and the known-answer harness
  (`tools/kat/`: the protocol's, and `cargo run -- expected` for `expected-outputs/`).

## What a human reads (`lean/spec/`, ~200 lines)
- `audit-verify.sh` (outside `spec/`), its header — what a reader of the spec must trust (the libraries, the Sail
  model, the binaries, the transcriptions); `lean/comparator/Challenge.lean` — what a claim is: every constant of
  `spec/` whose type is `Prop`.
- `Machine/State.lean` — the ROM geometry (2^22-byte ROM, or 2^19 for the L1 wrap) and the machine state of each
  (registers, PC, the ROM image (fetches, and LOADs below `ROM_END`), RAM (with shadow RAM below `ROM_END`, reached
  only by delegations), the non-determinism input). The program theorems are for the regular geometry; the
  machine-level ones (delegation runs, our spec = Sail, the interpreter) for every geometry.
- `Machine/Delegations.lean` — Airbender's delegations (precompiles), one call per instruction: Blake2s round (`0x7c7`)
  and `G` (`0x7c8`), u256 bigint (`0x7ca`), Keccak special5 (`0x7cb`) and Keccak-f1600 (`0x7cc` … `0x7ce`);
  `Accepted`: Airbender's setup accepts the binary (delegation run lengths, the 361-call Keccak-f1600 pattern). Built
  from `Machine/Blake2s.lean` (Blake2s constants, `G`, one round), `Machine/BlakeRoundMask.lean` (the round circuit's
  masked schedule; on a one-hot mask it is the reference round: `BlakeRoundOneHotClaim`) and `Machine/Keccak.lean`
  (Keccak-f[1600], FIPS 202).
- `Machine/DelegationRuns.lean` — what a run of calls computes, stated with those standard definitions: 7 (10) round
  calls = the 7-round (RFC 7693 10-round) Blake2s compression, or `hash2` (its 10-round version) in compression mode;
  56 (80) `G` calls = 7 (10) Blake2s rounds; 649 special5 / 361 f1600 calls = Keccak-f[1600]; delegation words in
  ROM run as these calls. Calls outside such a run (another layout or control word) are undefined behaviour.
- `Machine/RV32.lean` — the machine: RV32IM as Airbender runs it (decoder from the encoding tables, one line of
  behaviour per instruction, memory map, the input read `csrrw rd, 0x7c0, x0` from a list of input words; anything
  else has no next state = unprovable).
- `Machine/Call.lean` — the register names of the RISC-V calling convention.
- `Machine/Spec.lean`, `Machine/SpecPoly.lean`, `Machine/SpecExt4.lean` — what the program should compute
  (`combine x = 3x + 1`, a polynomial over Mersenne31, a polynomial over BabyBear's `F[w]/(w⁴ - 11)`), and
  `Machine/SpecBlake.lean` (Blake2s compression, RFC 7693, 7 rounds), `Machine/SpecFS.lean` (the challenge and the
  claim the program checks), `Machine/SpecMerkle.lean` (the two-to-one hash, the root a path leads to, how the path is
  read).
- `Machine/Theorems.lean` — the final statement `ProgramCorrectOf`: under its `Assumptions` (from reset, with the image
  loaded, RAM zero and an input starting with the five words and the claim): if the claim is right, the program
  reaches its final self-jump with the outputs in `a0 … a7` and stays there; if it is wrong, no run ever reaches it.
  `NonVacuousOf`: the assumptions can be met, with a right and with a wrong claim. `ProgramCorrect` (plain image) and
  `ProgramCorrectMop` combine them (both proven).
- `Machine/Vectors.lean` — the standards' test vectors: Blake2s (RFC 7693) and Keccak-f[1600] give the published
  results, and the Keccak slot map matches Airbender's table (proven by evaluation).
- `Machine/SailAgreement/Airbender.lean` — the Airbender machine as the official Sail RISC-V model plus a short list of
  changes, each marked `-- Airbender:` (needs the generated Sail model, `tools/sail/README.md`).
- `Machine/SailAgreement/Interpreter.lean` — `runSail` (`Machine/SailAgreement/Machine.lean`, the kernel-evaluable
  interpreter the machine uses) against lean-sail's own `interpretSailEffects`: every `runSail` run and every machine
  run is one under lean-sail's interpreter (`RunSailSimulationClaim`, `MachineRunIsSequentialClaim`).
- `Machine/SailAgreement/Theorems.lean` — our spec = Sail: `DecodeIsSail`, `StepIsAirbender`, and `ProgramCorrect`
  on the Airbender machine itself.
- `Protocol.lean`, `Protocol/` — the verifier algorithms of the protocol appendix as the code runs them (behaviour only,
  no soundness), for both protocols, to check the RISC-V verifier binaries (Algorithm 1a) and the L1 verifier (Algorithm
  1b) against: a `ProvingPath` is one proving path (field, proof encoding, Fiat–Shamir transcript: BabyBear with
  Blake2s, Proth120 with Keccak256, the compression or permutation a parameter); an algorithm is a `Verifier path` that
  reads the proof, keeps the transcript and rejects at an appendix step, one line per step. Where the code differs from
  the appendix the Lean follows the code (`-- code:`). So far Algorithms 1b (TerminalStatement, with Algorithm 3b an
  argument), 8 (CloseMemory) and 9 (UpdateProgramHistory).
- `Fields.lean`, `Fields/` (library `Fields`, imports only Mathlib) — the protocol's two fields as Mathlib `Field`s,
  so the protocol spec is stated over a standard field: `Fields/BabyBear/Defs.lean` (BabyBear's quartic extension
  `E4`, its operations, the inverse by the tower `F[α][β]`), `Fields/Proth120/Defs.lean` (`q = 7·2^120 + 1`), and the
  `Field`s `Fields/BabyBear.lean`, `Fields/Proth120.lean`, whose operations evaluate fast in the kernel.
  The field laws are claims (`E4.FieldLaws`, `QPrime`), proven in `lean/proof/Proof/Fields/`
  (primality by Lucas, 11 and -11 non-squares); what needs a field takes them as an ordinary argument
  (`laws : E4.FieldLaws`, `qPrime : QPrime`).
- `lean/generated/verifier-binaries/Image.lean`, `ImageMop.lean` — generated byte copies of `demo/build/app.bin`,
  `demo/build/app_mop.bin` + symbol addresses (checked by `dev-build.sh`).

## The tests (`lean/test/`, not audited)
A double check of the spec for whoever changes it; someone who has reviewed `lean/spec/` does not need them.
- `Test/Machine/Checks.lean` — known answers from Airbender's VM (`lean/generated/expected-outputs/`): runs of both
  images on four inputs (outputs; stuck on a wrong claim, a wrong root, a 33-level path) and of each delegation.
- `Test/Fields/Checks.lean` — the fields' operations on sample values, through their Mathlib `Field`s.
- `Test/Protocol/` — known answers for the protocol's algorithms from the pinned code (printed by `tools/kat/`, a
  standalone cargo project; this part is run by hand, not by `dev-build.sh`) and standard hashes. They hold for any
  proof of the field laws (`∀ laws : E4.FieldLaws, …`).
- `Test/Proof/` — their proofs: `Machine/`, corollaries of the final theorems and the delegation runs, the values by
  evaluation in the kernel (Ext4 through the computable `Fields.BabyBear.E4`, `E4.lean`); `Fields/` and `Protocol/`,
  by evaluation in the kernel.

## Everything else (`lean/proof/`, kernel-checked, not meant to be read)
- `Proof/Sym/` — a verified symbolic executor for straight-line code (value DAG, soundness, side-condition checker,
  readback; `sym_block`/`sym_run` run it once in the kernel per block).
- `Proof/RV/` — proofs on the RV32 spec: memory/step lemmas, generated per-word `decode` lemmas and code lists
  (`lean/proof/gen/words.sh`), tactics, per-function proofs (`Combine`, `Poly*`, `Memcpy*`, `Init`, `MulAddMop`,
  `MulAdd/`, `Horner*`, `Ext4Poly/`, `Ext4PolyMop`, `Blake/`, ...), `main` (`Main/`: blocks between calls, the
  whole program `Main/Run`), link check + final proofs (`FinalPlain`, `FinalMop`). Plain-Rust arithmetic: the
  executor's DAG is cut at the field operations (`lean/proof/gen/clusters.sh`, `lean/proof/gen/blake.sh`; cut points
  found by evaluation, untrusted) and each piece is proven (`BBPlain`, `Blake/Lemmas`).
- Interfaces that keep proofs local (a change re-proves only its own file): `RV/DecodeShape.lean` (what a decoded
  instruction looks like) and `RV/DecodeCsr.lean` (the CSR table) are the only lemmas downstream proofs use about
  the decoder besides `Equiv/Decode.lean`; `RV/Frame.lean` (a stack frame's stores as a list); `RV/Merkle/Contract.lean`
  and `RV/Merkle/MFrame.lean` (`merkle_step`'s contract, `merkle_check`'s frame), so its parts build in parallel;
  `RV/Geometry.lean` (the ROM sizes as facts: proofs for every ROM geometry never unfold `ROM_END`; only
  `Equiv/MemLemmas.lean` evaluates the memory map, one case per geometry).
- `Proof/Deleg/` — the delegation runs (`Machine/DelegationRuns.lean`): Blake2s rounds and `G` by induction over the
  calls; Keccak through a slot view of the 31 lanes, one lemma per call kind, five stages per round.
- `Proof/Sail/` — the official Sail RISC-V model route (Airbender config, oracle evaluator, `kernel_rfl`).
- `Proof/Equiv/` — our spec ⇔ Sail: decoder walk, symbolic Sail runner (`sail_run`), per-layer memory lemmas,
  per-instruction execute lemmas, `StepIsAirbender`, final transfer (`Final.lean`).
- `Proof/Fields/` — the field laws of `lean/spec/Fields/`.

## Other
- `demo/` — Airbender-style no_std guest, build flags, `build.sh` (deterministic).
- `lean/dev/LakeRules.lean` and `lean/dev/LakeRules/` — the fast rules, one small file each (library `LakeRules`, a
  default target; a broken rule fails `lake build`): every claim named in `config.json` and proven with the standard
  axioms, `spec/` imports only the spec and the trusted libraries, no added axiom or unsafe code, every file a
  `module`. `lean/dev/test_lake_rules.sh` (by hand, after an edit under `lean/comparator/` or `lean/dev/LakeRules/`)
  checks that the build rejects cheating.
- `tools/sail/` — the config and pins of the Sail RV32 Lean model, which step 1 of `audit-verify.sh` generates. The
  lean-sail library it needs is a Lake dependency, pinned by tag in the model's own lakefile (no upstream licence,
  so never committed). The generated model (`lean/generated/SailRV32/`) is gitignored: never commit it or
  any other large/generated data (this is a public repo; see `LOG.txt`).
- `tools/kat/` — known answers for `lean/test/Test/Protocol/` from the pinned crates (`cargo run`, by hand).
- `lean/dev/check.sh` — build Lean modules under the project limits (60 s, 4 GB).
- `lean/dev/module_budget.py` — `dev-build.sh`: every module compiles in at most 30 s of CPU, scaled by the CPU time
  of `lean/dev/budget_calibration.lean`; and the report of unused declarations of `proof/`
  (`lean/dev/budget_unused.lean`), in `lean/.lake/unused-proofs.txt`.
- `LOG.txt` — PLAN / TODO / DONE (pick up work from here). `docs/` — design notes.
