# Lean strategies: operating, proving, specifying

How to work on the Lean side (`lean/`): run the checks, keep proofs in `proof/` fast and modular, keep the spec in
`spec/` short and complete. General rules only; the file map is in [`../README.md`](../README.md), the trust layout
in [`architecture.md`](architecture.md).

The project proves Airbender's guest binaries correct: `spec/` states what they must compute on the Airbender
machine (RV32IM as Sail defines it, plus Airbender's changes and its precompiles, called delegations); `proof/`
proves it. The trusted base is the Lean kernel, Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), the official Sail RISC-V model, and what `spec/` states.

**No `sorry`, anywhere.** Not in `spec/`, not in `proof/`, not in tests or helpers, not temporarily in a commit. Work
in progress stays uncommitted until it is proven. This is enforced, not just a convention: every library is built
with `-E hasSorry`, which turns Lean's "declaration uses `sorry`" warning into an error (Lean's analogue of
`#![forbid(unsafe_code)]`).

---

## 1. Operating the system

### 1.1 `dev-build.sh` is the definition of "done"

`./dev-build.sh` rebuilds the guest binaries and every generated artifact (Lean images, code lists) and checks they
match what is committed; builds everything in one `lake build`: the spec, the proofs, the Sail equivalence, the audit's
challenge and solution (`lean/comparator/`), and the fast rules, which enforce the spec/proof split (3.5, 3.6), among
them that every claim of the spec is proven with the standard axioms only (`lean/dev/LakeRules/ClaimsToProofs.lean`);
then runs the tests (`lake test`) and checks the module budget (2). It predicts the audit (1.5), which is what a reader
trusts. Checks are part of the build wherever they can be, so a broken rule is a build error, not a script's verdict.
Anything it does not check does not count. Known answers from Airbender's Rust on sample inputs are tests
(`lean/test/`), proven like claims but not part of the spec or the audit: `lake test` fails if one has no proof or uses
more than the standard axioms (`lean/test/Test.lean`).

- **Every claim of the spec is proven in `proof/`.** A claim is a constant of the spec whose type is `Prop`; the
  build fails if `lean/comparator/config.json` does not name it, or if no theorem of `proof/` states exactly that
  claim. When you add a claim to `spec/`, name it in `config.json` and prove it in `proof/` with a theorem whose
  statement is the claim itself.
- **Axioms are checked exactly.** Only the three standard axioms, for each claim's theorem
  (`lean/dev/LakeRules/ClaimsToProofs.lean`). No `sorry`, no `bv_decide` or `native_decide` (they add axioms).
  `omega`, `bv_omega`, `decide`, `decide +kernel` are fine.
- **Generated files are compared to the git index.** Stage (`git add`) regenerated files before running, or the
  check fails on a stale index.
- **The Sail model is generated from pinned sources, not committed** (step 1 of `audit-verify.sh`). Changes to how
  Sail is configured (which extensions it offers) go through its config; every behavioural difference from Sail lives
  in Lean (3.1).
- **The trust checks run on every build** (3.6): claims stated only in `spec/`, `spec/` imports nothing else, no axiom
  or `sorry` anywhere, no escape hatches outside the listed tactic code, only standard axioms. What leaves nothing in
  the environment (`example`s, commands, executables) is checked by a short text search in `dev-build.sh`.

### 1.2 Iterating quickly

- One file, dependencies already built: `lake env lean <file>`. A module and its imports: `lake build <Module>`.
  Never build the whole workspace to check one file.
- Profile a slow file with `set_option profiler true` and `profiler.threshold` in a scratch copy; read where the
  time goes (simp, omega, kernel type checking, symbolic evaluation) before changing anything.
- Measure per-module build times from `lake build` output, and the critical path (the longest chain of module times
  through the import graph). Wall time is bounded by the critical path, not the sum.
- Measure on a quiet machine. Timings under parallel load are off by 2–4×; compare CPU (user) time when you can't.

### 1.3 Lean modules: what an edit rebuilds

Every file that can be a Lean module is one (`module`, `public import`, `@[expose] public section`). A module's
`.olean` has a public part (statements, and definition bodies, all exposed) and a private part (theorem proofs).
Lake rebuilds an importer only when the public part of an import changes: an edit inside a proof rebuilds that module
alone (measured: 5 modules instead of 146), while an edit to a statement or a definition rebuilds everything
downstream. A file that reaches the Sail model cannot be a module (Sail and lean-sail are not); such files read every
import whole, so any edit below them rebuilds them. `lake` hashes content, so `touch` alone does nothing. So:
- An edit to a widely imported statement or definition costs a large rebuild. Keep such files small and stable, and
  keep imports narrow.
- A proof should import the smallest module that states what it needs (an interface or contract), not the module
  that proves or defines everything (2.1, 2.2).
- The machine includes its delegation (precompile) semantics, so an edit to a delegation definition rebuilds
  everything that depends on the machine. Batch such edits.

Keeping the conversion working (the build fails on a file that could be a module and is not; a new file starts
with `module`, `public import` for its imports, `@[expose] public section`; generators emit module headers
themselves):
- A theorem proved by the term `rfl` is a `dsimp` lemma for importers; `by rfl` is not. Keep `:= rfl`.
- A command that adds a definition (`addDecl`) must do so under `withExporting`, or importers (and their kernel
  checks) get it without its body, as an axiom.
- An instance derived inside a `meta` section is meta-only: `decide` cannot unfold it. Derive it in an ordinary
  module.
- A command or tactic that evaluates a term while elaborating (`sym_run`, `sym_unfold`, …) needs the term's
  definitions through `public meta import`; add those imports to the files that use one.

### 1.4 Toolchain: latest stable, upgraded deliberately

Track the latest stable Lean release (not release candidates) with the Mathlib tag made for it. Lean evolves fast,
and newer releases bring features and performance. Pin both, so every check is reproducible, and upgrade as one
deliberate change: bump the toolchain and Mathlib together, update what depends on them (patches to pinned
libraries, version-matched tools), fix what breaks, run `dev-build.sh`, commit. Never mix an upgrade with other work, so
breakage and timing changes are attributable.

**The Sail model is the compiler's output, unedited.** Prefer moving the pins to a version that needs no patch over
carrying one: every patch or post-processing step is something a reader must check. When upstream changes the shape
of the generated code (Lean 4.35+ rejects a data-carrying constructor whose tag exceeds 243, lean4#8930, so the Sail
compiler now splits the `instruction` type by first letter), adapt the spec's mapping and the proofs to the new
shape; do not generate a smaller or reshaped model, which would change the trusted model.

### 1.5 The audit: a few commands, rarely

`audit-verify.sh` is a few commands: it generates the Sail model (upstream's compiler, release and command, with our
config), checks that the Lean images are the committed binaries, and runs `lake comparator`, with checkers that ship
with the pinned toolchain. Keep it that way: everything of ours that the audit runs is read by an auditor (its
header lists it), so it holds no generator and no script of ours. The comparator's inputs are three committed files
in `lean/comparator/`: `config.json` (the theorems, the permitted axioms, the kernels),
`Challenge.lean` (a rule: every constant of the spec whose type is `Prop` is a theorem without a proof; it fails
unless `config.json` names each of these, it loads every file of `spec/`, and the spec imports only the spec and the
trusted libraries) and
`Solution.lean` (each theorem proven by its theorem of `proof/`; not read, since a mistake there can only make the
check fail). The comparator checks that each solution theorem proves the challenge's statement with the permitted
axioms, by Lean's kernel and by external kernels over an export of what the claims use. It guards against tactics or
other metaprograms that might add declarations without the kernel. Declarations no claim uses (unused lemmas, spec
definitions no claim mentions) are not in the export: only the normal build's kernel checks them, no second one.
The audit takes about 25 min, so it is not part of `dev-build.sh` and never run per commit: run it by hand, before a
release. The comparator builds and exports in a `bwrap` sandbox on Linux; macOS has none, and it runs there only with
an explicit flag.

Whatever is not needed to trust the result is development tooling (`lean/dev/`): fast rules that predict the audit,
the module budget, tests. Keep the two apart, so that the audited set stays small.

To re-check every declaration with a second kernel, `lake check` (since Lean 4.35) is an option on Linux only (it
exports in a `bwrap` sandbox): one export and one replay for the whole package, about 1 h for a Mathlib project, with
nothing cached between runs; `lake check --paranoid` also runs independent kernels (lean4lean, nanoda and others). Its
targets (the lakefile's default targets) must then cover every final proof module, not only `spec/`: replaying
`spec/` checks that the statements are well-formed, not that they are proven.

### 1.6 Working with several agents or sessions

- One writer per worktree at a time. Two sessions (or a forked session) on the same files overwrite each other and
  race on the build. Stop one before the other continues.
- Parallel agents get disjoint files. Shared helpers they create go in new modules; existing shared modules are only
  extended, never changed under another agent.
- After parallel work, reconcile: one version of each helper (2.5), no unused declarations (2.6), then one
  `dev-build.sh` run and one commit.

---

## 2. Keeping `proof/` fast and modular

Budget: about 10 s per module, 30 s of CPU at most, checked by `dev-build.sh` (`lean/dev/module_budget.py`: the CPU
time of each module's `lean` process, recorded during the build, a module over budget compiled again alone; scaled
by a pinned calibration file's time on the machine against the reference machine). A slow proof is a design problem,
not a limit to raise.

### 2.1 Do less prover work first

The order of remedies for a slow proof:
1. **Lemmas proven once instead of per-instance reasoning.** If a fact is re-derived at each use (one `bv_omega`
   per address, one unfolding per call), state it once in general form, prove it once, cite it. Represent repeated
   structure as data (a list of stores, a list of calls) and prove lemmas over the list.
2. **Interfaces instead of unfolding.** A proof must not unfold a table, a decoder or a large definition. It uses one
   lemma stating the property it needs. Then extending the table re-proves only that lemma.
3. **Symbolic execution for straight-line code.** Use the verified symbolic executor on whole blocks rather than
   stepping one instruction at a time with `simp`.
4. **Only then split for parallelism** (2.3).

### 2.2 Contracts separate from proofs

What a caller relies on (a function's precondition and postcondition, a frame's invariants) goes in its own small
module. Callers import the contract, not the callee's proof, so callee and caller build in parallel and a change to
one proof does not rebuild the other.

### 2.3 Splitting is second-line

Splitting a file does not reduce work: each module pays its import loading, so total CPU goes up. It only shortens
wall time, and only for a proof that is already lean but long and serial, is on the critical path, and has idle
cores to run on. Off the critical path it only costs. For a long symbolic block there is a tool that cuts its check
into parts built in parallel and glues them back with unchanged statements; use it under the same conditions.

### 2.4 Proof hygiene

- Kernel evaluation (`decide +kernel`, `rfl` on computations) is fast on closed terms and slow or stuck with free
  variables. Split cases first, then evaluate closed facts. Put one small evaluated fact per definition in its own
  lemma and reuse it.
- `rw` closes goals by `rfl`, which can unfold large definitions; prefer `simp only [...]` with named lemmas when the
  remaining goal is big.
- Avoid context-wide tactics in big contexts: `simp_all`, `set`. Use `simp only` with names, and plain equations
  (`obtain ⟨x, hx⟩ : ∃ x, x = … := ⟨_, rfl⟩`).
- `split`/`split_ifs` also split `if`s hidden inside definitions and proof terms; use `by_cases` with a named
  hypothesis where that matters.
- Heartbeat limits are regression guards: set a small explicit limit a little above the measured cost, never `0`.
  A proof that hits it got slower and should be fixed, not given more budget.

### 2.5 One helper per job

Reuse first. Before writing a helper lemma or tactic, look for one that does the job, and extend it rather than add
a parallel one with a different shape. Generic helpers live in the shared toolkit; helpers specific to one function
live next to its proofs. Two versions of the same helper are a defect to merge. The one exception is performance: a
specialised helper is fine where the generic one is measurably slower, and the reason is noted next to it.

### 2.6 No unused Lean

Every module and every declaration must be used by a final theorem. Delete demos, debug commands, exploratory
proofs and dead lemmas; do not keep a file "for later". A check worth keeping (a sanity fact about the machine) is
stated in `spec/` and made part of a final theorem, so it is both used and verified. Find dead code by computing the
transitive closure of the constants the final theorems use and listing declarations outside it (the build writes that
list, `lean/.lake/unused-proofs.txt`, from `lean/dev/budget_unused.lean` and `lean/dev/module_budget.py`).

No warnings either: an unused simp argument, a tactic that does nothing or never runs, an unused variable is dead code
too. Every Lean warning in our modules is an error (`warningAsError`), and `dev-build.sh` fails on any warning Lake
reports about our files. Delete the dead code; never silence a linter.

---

## 3. Keeping `spec/` short, readable and complete

`spec/` is what a reviewer reads; everything in `proof/` follows from its statements. It should be short enough to
read in full and need no Lean expertise beyond definitions.

### 3.1 Standard definitions plus deviations

Build the spec on well-known, independently maintained definitions, and state our objects as short lists of
deviations from them:
- the machine: the official Sail RISC-V model, plus each change from it marked in place where the machine is
  defined, and an equivalence theorem showing the readable spec is that machine;
- hash functions: RFC 7693 (Blake2s), FIPS 202 (Keccak-f[1600]);
- arithmetic: Mathlib (`ZMod`, polynomials).

This serves both sides: the reviewer reads a few lines of deviation instead of a whole definition, and the proofs
show "equal to the standard, except for these cases" instead of re-deriving the standard.

### 3.2 Small partial steps, then composed theorems

An operation performed in steps (a precompile called many times, such as a Blake2s round or a Keccak step) is
specified as one small definition per step, partial on purpose. Using a step outside its documented protocol is undefined behaviour: the
spec says what the step does and claims nothing else. Separate theorems state that the steps, used as documented,
compose to the standard operation. The reviewer checks small definitions; the composed theorems carry the meaning.

### 3.3 Final theorems are not vacuous

A theorem whose assumptions can never hold, or whose conclusion has a branch no input can reach, is true and says
nothing. So name the assumptions once (one definition, used by the theorem) and state, in the final theorem itself,
that they can be met: one witness per branch of the conclusion. Prove facts about standard definitions (test
vectors, tables) the same way, by evaluation in the kernel, instead of running them as tests.

### 3.4 Direction of trust

The model must accept at least everything the real system accepts. Then "no run reaches a bad state" in the model
covers every run of the real system; a model that rejects something the system accepts would make such claims
vacuous for those runs. Where the model is wider than the reference (Sail) or than another implementation, list the
difference explicitly. The equivalence with Sail is a check on `spec/`, not a replacement for reading it: it is
how wrong spec lines get found.

### 3.5 Everything trusted is visible in `spec/`

A reader must be able to see, next to `spec/`, every assumption the final theorems rest on. The header of the audit
script lists them, briefly enough to take in at a glance: the Lean kernel and its standard axioms, each external
library the spec is stated in, the generated artifacts and how they are checked, the standards transcribed, and the
sources of system-specific facts. `comparator/Challenge.lean` holds, as Lean data, the list of trusted libraries, and
the few lines of code that go through the files of `spec/`, check their imports and state the claims, so the audit reads exactly
what the reader reads.

Proof-search code is not trusted: the kernel re-checks everything it produces. It may use `unsafe` evaluation or
`partial` functions, but only in the modules listed in `tacticModules` (`dev/LakeRules/NoAxiomsOrUnsafeCode.lean`).

### 3.6 What the trust checks enforce

The first two are checked by the audit and, in seconds, by the fast rules (`lean/dev/LakeRules/`); the rest by the
fast rules only.

- Every claim of the spec (a constant of `spec/` whose type is `Prop`, `lean/comparator/Challenge.lean`) is stated
  exactly by a theorem of `proof/` that uses only the standard axioms.
- `spec/` imports only itself and the trusted libraries; it imports no proof.
- No module of ours declares an `axiom` or uses `sorry` or native evaluation (`native_decide`, `bv_decide`);
  `unsafe`, `partial`, `implemented_by` and `extern` appear only in the listed tactic modules; `spec/` has no command
  or macro, and no `sorry` or native evaluation in its examples.
- Every file that can be a module is one. Unused proof declarations are listed (a report, not a failure).

Adding a library, an assumption or a tactic module is a change to that file, visible in review.

### 3.7 What goes where

| `spec/` | `proof/` |
|---|---|
| Machine state, decoder rows, one line of behaviour per instruction kind | Lemmas about the machine, the executor, tactics |
| Contracts and what programs should compute | Per-function proofs of those contracts |
| Final statements, including the sanity facts that pin down the machine | The proofs those statements name |
| Standard definitions and the deviations from them | Generated code and generated lemmas |

- A definition that is only a proof convenience belongs in `proof/`.
- If a `spec/` line needs a comment to be understood, restate it as a standard definition plus a deviation.
- Edit `spec/` rarely and deliberately; every edit rebuilds what depends on it (1.3).

---

## 4. Checklist for a change

1. Put each new statement or definition in the right layer (3.7).
2. Reuse helpers; if one is missing, add it to the shared toolkit in general form (2.5).
3. Prove general facts once and cite them (2.1); keep contracts separate from proofs (2.2).
4. Measure the module (1.2); if it is slow, do less work before splitting (2.1, 2.3).
5. Check that nothing you added is unused (2.6), that every new claim has a theorem of `proof/` stating it exactly
   (1.1) and states that its assumptions can be met (3.3), and that a new library, assumption or tactic module is listed
   in the trust file (3.5).
6. New files are modules (1.3). Stage generated files, run `./dev-build.sh`, commit with Conventional Commits.
