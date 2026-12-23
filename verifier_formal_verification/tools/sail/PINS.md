# Pins (everything step 1 of `audit-verify.sh` consumes)

| What | Pin | Notes |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0` | the compiler targets 4.34.1 (the generated `lean-toolchain`); as a dependency of our package the generated files build unchanged on 4.37 |
| Sail compiler | `rems-project/sail` @ `e2275f8877e82c6d9ca1039d8ee1559603ea80a7` | head of its main branch (`sail2`) on 2026-12-22 (commit of 2026-12-18). An unreleased commit because no release can generate this Lean model. Tried 2026-12-21/22: the `0.20.3` release (`3df5403`, 2026-09-23) rejects sail-riscv at `extensions/Sdtrig/sdtrig_regs.sail` ("Unsupported register type", a register holding a tuple); `2ba3212` (2026-10-09, an earlier pin) generates Lean for 0.17.1 that does not compile (`MemoryTriggerPayload` in `Defs.lean`: "don't know how to synthesize placeholder"; a later commit fixes it, which one was not tested); `e9e7eb3` (head on the day 0.17.1 was released) breaks two struct updates across lines (fixed 2026-12-10). Upstream's own Lean CI builds Sail from the head of its main branch (`compile-lean.yml`: `sail-version: "latest"`). sail-riscv requires version `0.20.3` (`cmake/sail_required_version.txt`), which this commit still reports. Installed by `opam pin add` into the current opam switch: opam records the commit, `sail --version` does not show it. Not verified: Linux (the model was only ever generated on macOS), the audit's sandbox. |
| sail-riscv | `riscv/sail-riscv` tag `0.17.1` = `23337e32c831e3cb569f5c3ffd7e3bfea1c62524` | the latest stable release (2026-12-08). Unpatched. Cloned once into `lean/generated/sail-riscv/`; `git diff --quiet 0.17.1` checks that the copy is exactly the release. |
| lean-sail | `rems-project/lean-sail` @ `e4745c82fe329f162700020dcd31da6b342473b9` | tag `v10` (2026-11-09) = `main` on 2026-12-15, upstream toolchain v4.34.1 (unused: Lake builds a dependency with our toolchain). Unpatched. Not committed (no upstream licence): a Lake git dependency of the generated package (its `lakefile.toml` requires `v10`), cloned by Lake into `lean/.lake/packages/Sail/`. |
| z3 | 5.1.0 (any recent z3 works; only used by Sail's constraint solving) | `~/.local/bin/z3` here |
| Sail config | derived in step 1 of `audit-verify.sh`, not committed | upstream's stock RV32 config (`rv32d_v256_e32.json`, written by upstream's CMake setup) with every extension off except `M`, `Zicsr`, `Zimop` and `Zbkb`, the 2 devices off and 4 base settings changed (see README); all other Airbender settings are made in Lean. |

No patches and no post-processing of the generated code (see README, "Output").

Generation: upstream's own `sail` command for its Lean model, with three differences; see README.md for them and for
what was tried and rejected.
