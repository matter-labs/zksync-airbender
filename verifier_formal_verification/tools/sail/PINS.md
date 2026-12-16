# Pins (everything `tools/sail/regen.sh` consumes)

| What | Pin | Notes |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0` | the generated `instruction` (361 data-carrying constructors) exceeds the constructor-tag limit Lean checks (since 4.35) when the type is declared (lean4#8930); `regen.sh` puts our `skip_inductive_codegen` (`lean/SkipCodegen.lean`, copied into the model as `SailRV32.SkipCodegen`) before it (see `docs/lean-strategies.md` 1.4) |
| Sail compiler | `rems-project/sail` @ `2ba321281cea18485f783da05c8a147a45d6b980` | prints `Sail 0.20.3 (sail2 @ 2ba3212)`; HEAD of `sail2` on 2026-10-12 (2026-10-09 commit "Apply --lean-line-width to all definition files"). sail-riscv requires version `0.20.3` (`cmake/sail_required_version.txt`). Built with opam switch `sail` (OCaml 5.4.1) on Linux. macOS (2026-10-13): `dune build --profile release` of this commit in an opam switch with system OCaml 5.5.1 (`sailsys`; the OCaml 5.2/5.4 switches segfaulted here), run from `_build/install/default` with `SAIL_DIR=…/share/sail` and `--plugin …/share/libsail/plugins/sail_plugin_lean.cmxs`; its output is byte-identical to the Linux model. The opam release `sail 0.20.3` does NOT work (Lean backend fails on Sdtrig). |
| sail-riscv | `riscv/sail-riscv` @ `6136f84326f41dbaf72daf43a3787195ea3bd1c6` | = tag `2026-10-12-6136f84` = `master` on 2026-10-12. The last stable release `0.15` (`549e723`, 2026-10-06) differs only in `V/vext_mem_insts.sail`, `V/vext_utils_insts.sail` and `prelude/prelude.sail` (the latter: "Simplify prelude binding for truncating division and modulus", used by DIV/REM). |
| lean-sail | `rems-project/lean-sail` @ `e4745c82fe329f162700020dcd31da6b342473b9` | tag `v10` (2026-11-09) = `main` on 2026-12-15, upstream toolchain v4.34.1 (unused: Lake builds a path dependency with our toolchain). Unpatched. Not committed (no upstream licence): `tools/sail/fetch-lean-sail.sh` (which holds this pin) fetches it into the gitignored `lean/generated/sail-rv32/lean-sail/` (and would apply any `patches/lean-sail-*.patch`; there are none). |
| Sail build dependencies | Exact package versions in `tools/sail/opam-packages.txt`; OCaml `5.4.1` in `regen.sh` | `--bootstrap-sail` installs exactly these into the `sail` switch. |
| z3 | 5.1.0 (any recent z3 works; only used by Sail's `--memo-z3` constraint solving) | `~/.local/bin/z3` here |
| Sail config | `tools/sail/config/airbender-base.json` | stock sail-riscv RV32 config (`tools/sail/config/rv32.json`) with CLINT, test interrupt generator, Zicntr, Zihintntl, Zicbop, Zicfilp, Zicfiss and Zca (+ Zcb/Zcf/Zcd/Zcmop) off (see README); all other Airbender settings are made in Lean. Copy in the package: `airbender-base.json`. |

Patches (all under `tools/sail/patches/`, applied in order by `regen.sh`):

* `sail-riscv-lean-missing-externs.patch`: three `val ... = {cpp: ...}` hooks (`event_csr_write_callback`,
  `event_callback`, `validate_event_selectors`) have no Lean implementation upstream at this commit, so the generated Lean
  does not compile (`Unknown identifier`). The patch gives each a trivial Sail body, exactly like the neighbouring
  `tlb_*_callback` / `ptw_*_callback` hooks already do (`function f(_) = ()`); `validate_event_selectors` returns `true`.
  None of them are reachable from instruction semantics except `event_callback` (a no-op trace hook).

lean-sail needs no patch since `v10` (it contains our former Lean 4.35 compatibility fixes, in its own form).

Post-processing of generated code (in `regen.sh`): `assert c "msg"` -> `«assert» c "msg"` (identifier quoting only);
`set_option backward.do.legacy true` in `RvfiDii.lean` only (build-time workaround, see README); `import SailRV32.SkipCodegen`
and `skip_inductive_codegen` before `inductive instruction` in `Defs.lean` (since Lean 4.35, see README).

Generation flavour: `SCOPE=full` (`--all-modules`), `VARIANT=proof`; see README.md for the alternatives and why.
