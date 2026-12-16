# tools/sail/ -- regenerating the Sail RISC-V RV32 Lean model

`tools/sail/regen.sh` rebuilds `lean/generated/sail-rv32/` from scratch from pinned sources (see `PINS.md`):

1. checks that `z3` is on PATH and finds the pinned Sail compiler, exactly `Sail 0.20.3 (sail2 @ 2ba3212...)`: on
   PATH, or in the opam switch this script owns (named after the pins, `airbender-sail-<version>-<commit>-ocaml<version>`;
   it never installs into another switch). If it is in neither (or with `--bootstrap-sail`), builds it in that switch
   with opam: the exact packages of `opam-packages.txt`, then `make install` (the checkout is named `sail2` so the
   version string matches). Needs opam >= 2, gmp and git; about 12 min, once per machine and pin.
2. shallow-fetches `riscv/sail-riscv` at the pinned commit and applies `patches/sail-riscv-*.patch`;
3. fetches lean-sail with `fetch-lean-sail.sh` (pinned commit, unpatched);
4. runs `sail --lean` with upstream's flags (taken from sail-riscv's `model/CMakeLists.txt`) and `config/airbender-base.json`;
5. post-processes (three mechanical edits, see below), assembles the Lake package `lean/generated/sail-rv32/`
   (`lakefile.toml`, `lean-toolchain` = v4.37.0, `SailRV32/*.lean` (plus `SailRV32/SkipCodegen.lean`, copied from
   `lean/SkipCodegen.lean`), `lean-sail/` (fetched, never committed), `airbender-base.json` (the config the model was generated with),
   `lake-manifest.json`, `PROVENANCE.txt`, `SailRV32Smoke.lean`).

Measured end to end from nothing (2026-12-16, Apple M3 Max, in an empty opam root): 16.5 min with the compiler
build, 4.9 min without it; both outputs byte-identical to the model in use. `verify.sh` runs this script when the
model is missing. `lake build` of the result: 4.3-4.5 min wall, 4.8 GB peak RSS, no errors.

lean-sail is NOT committed: upstream has no licence, so this public repo must not carry a copy. `fetch-lean-sail.sh`
(called by `verify.sh`, `lean/check.sh` and `regen.sh`) fetches the pinned commit into the gitignored
`lean/generated/sail-rv32/lean-sail/` and applies any `patches/lean-sail-*.patch` (none since v10); it is a no-op when
that copy is already current (stamp file `.fetched` = commit + patch hash).

## Choices

### Module scope: everything (`SCOPE=full`, default)
`--all-modules`, as upstream's CMake does. The whole RV32 model builds fine (174 generated files, 51 MB, 4.5 min,
4.8 GB peak), so no restriction is needed. We tried a short list (`SCOPE=min`: `main I_insts M_insts Zicsr_insts`,
which still drags in F/D/H/A/Zicbom/Zicfilp/Sdtrig through `postlude`'s `requires`; 135 files, 11 MB, 2 min, 2.3 GB)
and rejected it: scattered functions such as `currentlyEnabled` have one clause per extension in the extension's own
module, so omitting modules leaves `currentlyEnabled` partial (44 of 139 `extension` constructors unmatched: B, Zb*, Zk*,
Zicond, Zihintpause, Zimop, V crypto, ...). Sail only warns, and the Lean model then fails at run time
(`init_model` -> "Pattern match failure at extensions/Zicboz/zicboz_insts.sail" while resetting misa). riscv-zkvm works
around this with an "omitted is disabled" rewrite of the fallback arm and extra modules; we avoid editing semantics.
With `SCOPE=full` there are no incomplete-match warnings from Sail and `currentlyEnabled` is total.
Filtering of unwanted instructions (CSR, FENCE, A, C, F/D, ...) is therefore left to our glue code, as intended.

### Variant (`VARIANT=proof`, default)
| VARIANT | flags | custom axioms | `#eval` | works with SCOPE=full |
|---|---|---|---|---|
| `default` | upstream default: `--lean-noncomputable`, `encdec_*` noncomputable, hooks = `axiom` (`RiscvExtras.lean`) | 75 (see below) | no | yes |
| `proof` | as `default` but hooks are concrete panicking defs (`RiscvExtrasExecutable.lean`) | none | no | yes |
| `executable` | upstream executable flags: nothing noncomputable, code is generated | none | yes | **no** (Lean IR tag limit: `instruction` has > 256 constructors; builds only with SCOPE=min) |

`default`'s axioms (all in `RiscvExtras.lean`): `plat_term_read/write`, `load/match/cancel/valid_reservation`,
`get_16_random_bits`, `sys_enable_experimental_extensions`, and ~65 `riscv_f{16,32,64}*` softfloat functions.
`try_step`, `execute`, `encdec_backwards`, `ext_decode`, `sail_model_init` all depend on some of them in `default`
(e.g. `encdec_backwards` on `sys_enable_experimental_extensions`; `try_step` additionally on `valid_reservation`,
`plat_term_write`, softfloat), which makes kernel evaluation of decode/step get stuck. In `proof` those are definitions
(`valid_reservation _ := false`, `sys_enable_experimental_extensions _ := false`, `panic` for the others, unreachable for
RV32IM) and `try_step`, `execute`, `ext_decode`, `encdec_backwards`, `currentlyEnabled`, `sail_model_init` depend only
on `propext`, `Classical.choice`, `Quot.sound` (`execute_RTYPE`: `propext`, `Quot.sound`).
Everything is `noncomputable` in `proof`/`default`, but that does not matter for the kernel: `decide +kernel` evaluates
`ext_decode` and a whole `try_step` (see `SailRV32Smoke.lean`; plain `decide` gets stuck on the well-founded
`hartSupports`/`currentlyEnabled`, `decide +kernel` does not). lean-sail's `SequentialState` (hash maps) is NOT
kernel-evaluable; the smoke test defines a function-based state (`FState`) and interpreter for that reason.

### Config (`config/airbender-base.json`; stock: `config/rv32.json`)
The config is baked in at Sail -> Lean generation time (`sail --config`: every `config a.b.c` becomes a constant, register
initialisers become values); `init_model ""` validates it at run time (`config_is_valid`) and resets.

Policy: **all Airbender choices live in Lean** (`lean/spec/Machine/Airbender.lean`: misa = I+M, memory map with misaligned
faults, instruction/CSR whitelist), where they can be reviewed and changed without regenerating. The JSON differs from
stock only where Lean cannot help (`diff rv32.json airbender-base.json`, marked `// AIRBENDER`):
* CLINT off and the test interrupt generator off: their stock MMIO addresses (0x2000000, 0xC000000) lie inside Airbender's
  RAM [2M, 1G) and Sail routes those addresses to the devices before looking at the PMA list.
* Zicntr off: `config_is_valid` requires a time source (the CLINT) for it. Its instructions are CSR reads, which the Lean
  whitelist rejects anyway.
* Zihintntl, Zicbop off: they re-decode base instructions Airbender runs as plain RV32I (`add x0, x0, x2..x5` -> NTL,
  `ori x0, rs1, imm` -> PREFETCH). Whether an extension is on is a compile-time constant (`hartSupports`), so Lean
  cannot switch it off. Zicfilp, Zicfiss off: landing-pad / shadow-stack checks in JALR and the step. Zca (and Zcb,
  Zcf, Zcd, Zcmop, which need it) off: no compressed instructions, so 2-byte-aligned jump targets trap, as in Airbender.
  Other extensions stay as stock: `Machine/SailAgreement/Airbender.lean`'s `Supported` rejects their instructions. (Switching
  every extension off fails `config_is_valid`: PMA attributes, `physaddr_bits`, FS/vector settings depend on them.)

### Patches and mechanical edits
* `patches/sail-riscv-lean-missing-externs.patch`: upstream HEAD (and release 0.15) declares three `val`s with only a
  `cpp:` extern (`event_csr_write_callback`, `event_callback`, `validate_event_selectors`) and no Sail body, so the
  generated Lean has "Unknown identifier" and does not compile at all, even `--all-modules`. We give them the same trivial
  bodies as the neighbouring `tlb_*_callback`s (`()` / `true`). Report upstream.
* lean-sail: none since v10 (it carries the Lean 4.34/4.35 fixes we used to patch in: the `MonadExcept (Sail.Error ue)`
  instance for `throw Error.Exit`, the `Nat` choice in `interpretSailEffects`).
* `lean/SkipCodegen.lean` (copied into the model as `SailRV32.SkipCodegen`, imported by `Defs.lean`) and
  `skip_inductive_codegen` before `inductive instruction` in `Defs.lean`: since Lean 4.35, declaring an inductive
  type computes each constructor's runtime layout and rejects a data-carrying constructor whose tag exceeds 243
  (lean4#8930); `instruction` has 361. The command elaborates the
  declaration unchanged but leaves those constructors without a layout (as 4.34 did) and makes any other code
  generation failure of the declaration leave it noncomputable. Nothing in the model is compiled
  (`--lean-noncomputable`), and the declarations sent to the kernel are the same, so it is not trusted.
  Checked (when the command still came from a lean-sail patch, i.e. without the import line): the generated `.lean`
  files with the command are byte-identical to the 4.35 model generated from the same pins in `cs_formal_verification`.
* `assert c "msg"` -> `«assert» c "msg"` in generated code (Lean 4.34 no longer resolves the bare identifier;
  lean-sail v10 keeps `assert` as an alias of its new `sail_assert`, which newer Sail emits).
* `set_option backward.do.legacy true` in `RvfiDii.lean` only: with 4.34's new `do` elaborator `print_rvfi_exec` (an
  RVFI trace printer) needed > 17 min and 13 GB; with the legacy elaborator 1 s. Not used by the ISA semantics.

### Smoke test
`cd lean/generated/sail-rv32 && lake build SailRV32Smoke`: config-independent checks with `decide +kernel` from Sail's reset state
(decode ADD/MUL, one `try_step` running ADD in the stock main memory at 0x80000000). The Airbender machine's checks are in
`lean/spec/Machine/Config.lean`.
