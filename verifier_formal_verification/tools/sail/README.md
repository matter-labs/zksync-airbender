# tools/sail/ -- the Sail RISC-V RV32 Lean model

Step 1 of `audit-verify.sh` generates the model; that script holds the commands (pins: `PINS.md`). `dev-build.sh`
runs the same step when the model is missing. Needs opam, z3, git, cmake (with a C compiler) and jq.

1. `opam pin add` installs the Sail compiler at the pinned commit into the current opam switch. opam records the
   commit; `sail --version` does not show it.
2. `git clone --branch 0.17.1` fetches the official sail-riscv release once into `lean/generated/sail-riscv/`;
   `git diff --quiet 0.17.1` checks that the copy is exactly the release.
3. One `sail` command writes the model. It is upstream's own command for its Lean model (`model/CMakeLists.txt` in
   sail-riscv) with three differences: our config, our output folder, and upstream's `RiscvExtrasExecutable.lean` in
   place of its default `RiscvExtras.lean`. The default declares about 75 platform and floating-point functions as
   axioms; with it the model's reset cannot be evaluated and our proofs fail (tested).

Measured (Apple M3 Max): the compiler install takes about 12 min, once (a second `opam pin add` changes nothing,
8 s); generation 6 to 7 min each run; Lean compiles the model in about 2 min (383 jobs).

Not verified: Linux (the model was only ever generated on macOS) and the audit's sandbox.

## Output (`lean/generated/SailRV32/`)
Exactly what the Sail compiler writes for the unmodified release, including its own `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain`. No patch, no edit, no post-processing, no file of ours. Gitignored, never
committed. `lean/lakefile.toml` requires it as the package `SailRV32` at path `generated/SailRV32`. The compiler
targets Lean 4.34.1; as a dependency of our package the model is built with our toolchain, 4.37. Never run `lake`
inside that folder.

lean-sail is not committed either: upstream has no licence, so this public repo must not carry a copy. The generated
`lakefile.toml` requires it (tag `v10`), and Lake clones it into `lean/.lake/packages/Sail/` (gitignored). It is
unpatched.

`lean/lake-manifest.json` is not committed: Lake writes it on the first build, resolving the tags that
`lean/lakefile.toml` (Mathlib) and the model's lakefile (lean-sail) name, and later builds reuse it.

## Config
No config file is committed. Step 1 of `audit-verify.sh` takes upstream's stock RV32 config (`rv32d_v256_e32.json`,
which upstream's CMake setup writes from `config/config.json.in`), drops its comments and applies the changes listed
there with `jq`:
* every extension off except the four Airbender's instructions need: `M` (mul/div), `Zicsr` (control registers),
  `Zimop` (the MOP instructions), `Zbkb` (rev8). Vectors and the two state-enable switches are shaped differently
  and are switched off by their own lines.
* the 2 devices off (CLINT, test interrupt generator): their stock addresses lie inside Airbender's RAM.
* 4 base settings changed, because Sail's own config validation rejects the stock values once those extensions are
  off: `memory.physaddr_bits` 34 → 32 (34 needs Sv32), `base.hpmevent_width_bits` 56 → 32 (56 needs Sscofpmf),
  `base.mstatus.fs_legal_states` and `vs_legal_states` → `ExtContext_Off` (`FourState` needs S, or F / vectors).

The config is baked in when the model is generated (`sail --config`: every `config a.b.c` becomes a constant, register
initialisers become values); `init_model ""` validates it at run time (`config_is_valid`) and resets.

Every other Airbender setting (misa = I+M, memory map, instruction and CSR whitelist) is made in Lean
(`lean/spec/Machine/SailAgreement/Airbender.lean`).

## Tried and rejected
* The Sail compiler's latest release, 0.20.3: "Unsupported register type" at `extensions/Sdtrig/sdtrig_regs.sail`
  (older commits: `PINS.md`).
* Upstream's CMake target `generated_lean_rv32d`: it hard-codes the stock config.
* The stock config: it conflicts with Airbender (devices inside RAM, compressed instructions, hint re-decodings).
* A published Lean model, `opencompl/sail-riscv-lean`: 64-bit only, Lean 4.29, last updated August 2026.
* Upstream's default `RiscvExtras.lean`: its axioms make our proofs fail (above).

## Smoke test
`lean/dev/SailRV32Smoke.lean`: checks of the generated model alone by the kernel (`decide +kernel`). Part of every
`lake build` (library `Dev`); alone: `lake build SailRV32Smoke` in `lean/`.
