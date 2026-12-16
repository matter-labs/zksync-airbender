import SpecProofGlue
import Machine
import Machine.SailAgreement
import Fields
import Protocol
import Proof
import Image
import ImageMop
import ExpectedOutputs

/-! # The trust statement, and the enforcement of the spec/proof split

This file says what a reader of the spec must trust and enforces the split between `spec/` (read by a human) and
`proof/` (checked by the kernel, not read): its rules run when `lake build` builds it (library `Safety`), and a broken
rule is a build error. It imports every module `lake build` builds (but the executable's root and the generators'
scripts, which nothing imports), so the rules see all of them.

What the final theorems claim is stated in `spec/` (its fields: item 7), in terms of the libraries listed below. A
reader trusts:

1. **Lean**: the Lean 4 kernel (the toolchain pinned in `lean-toolchain`) and its three standard axioms `propext`,
   `Classical.choice`, `Quot.sound`. Every claim's proof uses only these (`SpecProofGlue.lean`, R-complete), no module
   uses `sorry` (`-E hasSorry` in `lakefile.toml`) and no module has a warning (`warningAsError`). `verify.sh` fails
   if a Lean source of ours names the option or the function that add a declaration without the kernel, turns off
   the `sorry` warning or evaluates natively (in an `example`), if an executable or generator of ours declares an
   axiom or holds `sorry` or unsafe code, and if `spec/` has a command, macro or elaborator (text searches, step 4:
   nothing in the environment shows these). `independent-verify.sh` re-checks every claim and all it uses with
   `lake comparator` (Lean's kernel and external kernels), by hand every few months at most; declarations no claim
   uses are checked by the build's kernel only.
2. **Mathlib** (pinned in `lakefile.toml`): `ZMod`, `Field`, `Fin` vectors, finite sums, `AdjoinRoot`, used to state
   the field arithmetic of the specs.
3. **The Sail RISC-V model** (`SailRV32`, generated from the official `sail-riscv` at the commit pinned in
   `tools/sail/PINS.md`, with Airbender's config `tools/sail/config/`) and the `lean-sail` library it runs on (`Sail`,
   pinned in `tools/sail/fetch-lean-sail.sh`, unpatched). The model holds one module of ours, `SailRV32.SkipCodegen`
   (`tools/sail/lean/SkipCodegen.lean`, an elaborator that changes only the compiler; `tools/sail/README.md`).
4. **The images** (`Image`, `ImageMop`): the guest binaries' bytes as Lean data. `verify.sh` rebuilds the binaries and
   checks the images equal them.
5. **Transcriptions of standards** in `spec/`: Blake2s (RFC 7693), Keccak-f[1600] (FIPS 202);
   `spec/Machine/Vectors.lean` states that they give the standards' test vectors (proven). Keccak256
   (`spec/Protocol/Proth120.lean`) gives the standard digest of no bytes (`spec/Protocol/Checks/`).
6. **Airbender facts** in `spec/` (its decoder table, its changes to Sail, its precompiles), taken from Airbender's
   sources as cited at each definition (`docs/airbender-notes.md`); the verifier algorithms of the protocol appendix
   (`spec/Protocol/`, behaviour only), from the appendix and the code as cited at each definition, with known answers
   from the pinned code (`spec/Protocol/Checks/`).
7. **The protocol's fields** (`spec/Fields/`, library `Fields`), Mathlib `Field`s: BabyBear's quartic extension and
   the Proth120 prime field. A reader reads their definitions and the `Field`s (`spec/Fields/*/Defs.lean`,
   `spec/Fields/BabyBear.lean`, `spec/Fields/Proth120.lean`). Their laws are claims like any other (`E4.FieldLaws`,
   `QPrime`, proven in `proof/Proof/Fields/`); what needs a field takes them as an argument (`laws : E4.FieldLaws`,
   `qPrime : QPrime`), and the known answers that evaluate through one hold for any (`∀ laws : E4.FieldLaws, …`).
8. **The expected outputs** (`ExpectedOutputs`, `generated/expected-outputs/`): the inputs and answers of the known
   answers of `spec/Machine/Checks.lean` (runs of both images and of the delegations) as Lean data, which the spec
   imports. `tools/kat` prints them (`cargo run --offline -- expected`; `verify.sh` fails on a difference) from runs of
   the binaries and of the delegation instructions on Airbender's VM (`riscv_transpiler`) and from Airbender's crates,
   not from the Lean spec; the file's header says how each was produced (three bigint answers are by hand). A wrong
   value makes its claim false, so it cannot be proven.

Proof-search code (tactics) may evaluate terms with `unsafe` code or loop with `partial` functions. It is not trusted:
the kernel re-checks everything it produces. It lives in the modules listed in `tacticModules`.

The rules (`#spec_proof_split` at the end of this file):
- **R-import**: every spec module imports only spec modules and `trustedLibraries`.
- **R-axioms**: no module of ours declares an axiom or uses `sorryAx` or native evaluation (`sorry` with its warning
  off; a claim's proof is also checked in R-complete); `unsafe`, `partial` (`opaque`), `implemented_by` and `extern`
  code only in `tacticModules`, each of which holds some. One exception, generated by Lean and not by us: the
  constructor-index shortcut `T.ctorIdx._impl` of an inductive type (`isCtorIdxShortcut` below says what it is).
- **R-complete**: `SpecProofGlue.lean` holds exactly one theorem per claim of the spec, named `Claim.<claim>`, whose
  statement is the claim, using only the standard axioms; and every theorem of `proof/` whose statement is a spec
  constant applied to closed spec arguments has a theorem with that statement there. A *claim* is a constant of a
  spec module that is a definition or an inductive type (a `class` too) of type `Prop`, without parameters, unless
  listed in `notClaims`; or a spec predicate applied to closed arguments, listed in `appliedClaims`.
- **R-module**: every module of ours is a `module` (Lean's module system) unless one of its imports is not (the
  generated Sail model and lean-sail are not, nor what imports them).
- **R-unused** (a report, never fails): the declarations of `proof/` that no claim's statement or proof and no spec
  declaration reaches, written to `.lake/spec-proof-unused.txt`. -/

namespace Trust
open Lean Elab Command Meta

/-- The libraries `spec/` imports and its statements are stated in (module name prefixes), besides `spec/`
itself. -/
def trustedLibraries : List Name :=
  [`Init, `Mathlib, `SailRV32, `Sail, `Image, `ImageMop, `ExpectedOutputs]

/-- The spec's own modules (module name prefixes). -/
def specModules : List Name := [`Machine, `Protocol, `Fields]

/-- Proof-search modules (tactics): `unsafe` or `partial` code, run at elaboration time only; R-unused skips them,
and each must hold such code (R-axioms). -/
def tacticModules : List Name :=
  [`Proof.Sym.Meta, `Proof.Block.ParSym, `Proof.RV.Tactic, `Proof.Equiv.Run, `Proof.Equiv.Walk, `Proof.Equiv.MemLemmas]

/-- Definitions of type `Prop` without parameters in the spec that are not claims (none so far). -/
def notClaims : List Name := []

/-- Claims that are a spec predicate applied to closed arguments: the predicate's name, then the last component of
each argument (a constant). -/
def appliedClaims : List Name := [`Airbender.MachineChecks.regular]

/-- Every module of ours (module name prefixes): the spec, the proofs, the images, the expected outputs and this
library. -/
def ourModules : List Name :=
  [`Machine, `Protocol, `Fields, `Proof, `Image, `ImageMop, `ExpectedOutputs, `SpecProofGlue, `SpecProofSplit]

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
def inList (m : Name) (l : List Name) : Bool := l.any (·.isPrefixOf m)

/-- Generated with a type, a constructor or by the elaborator (not written as a declaration). -/
def autoDecl (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  u.hasMacroScopes || u.isInternal || isReservedName env n || env.isConstructor n || isAuxRecursor env n
    || isNoConfusion env n || isRecCore env n || isMatcherCore env n || env.isProjectionFn n ||
  match n with
  | .str p s => s.startsWith "proof_" || s.startsWith "match_" || s == "eq_def"
      || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
      || (env.isConstructor p && ["injEq", "inj", "sizeOf_spec", "elim"].contains s)
      || ((env.find? p).any (· matches .inductInfo _) && ["ctorIdx", "ctorElim", "ctorElimType", "toCtorIdx",
          "noConfusionType", "ndrec", "ndrecOn", "ofNat"].contains s)
  | _ => false

/-- The one kind of `unsafe` code allowed outside `tacticModules`: a shortcut Lean itself generates (since 4.36), not
written by us. For every inductive type `T`, Lean defines `T.ctorIdx`, the position of a value's constructor in the
type's declaration (`RV.Op.add ↦ 0`, `RV.Op.sub ↦ 1`, …): a case split, which the kernel checks like any definition.
So that running it is fast, Lean attaches to it (`implemented_by`) the compiled shortcut
`T.ctorIdx._impl := fun x => getObjTagNat x`, which reads that number from the value's tag in memory: `unsafe`.
No proof sees the shortcut: the kernel uses the case split, and no proof here trusts compiled code (no native
evaluation: R-axioms, `verify.sh`). This accepts exactly that pair and nothing else: by name, for an inductive type,
the shortcut only if its whole body is `getObjTagNat x`, the case split only if implemented by its own shortcut. -/
def isCtorIdxShortcut (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  let ofInductive (t : Name) := (env.find? t).any (· matches .inductInfo _)
  let rec body : Expr → Expr
    | .lam _ _ b _ => body b
    | e => e
  match n with
  | .str (.str t "ctorIdx") "_impl" =>  -- the shortcut
    ofInductive t && match ci with
      | .defnInfo v => v.safety == .unsafe && (body v.value).isAppOfArity ``getObjTagNat 2
          && (body v.value).appArg! == .bvar 0
      | _ => false
  | .str t "ctorIdx" =>  -- the case split: not unsafe itself
    ofInductive t && !ci.isUnsafe && Compiler.implementedByAttr.getParam? env n == some (n.str "_impl")
  | _ => false

/-- `Claim.<head>.<argument>…` for a claim statement `head arg…` (each argument a constant), if it is one. -/
def claimName? (t : Expr) : Option Name := do
  let .const h _ := t.getAppFn | none
  t.getAppArgs.foldlM (init := h) fun n a => do
    let .const c _ := a | none
    some (.str n (c.getString!))

elab "#spec_proof_split" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => mods[i.toNat]!
    | none => env.mainModule  -- declared in this file
  let isSpec (n : Name) : Bool := inList (modOf n) specModules
  let mut errs : Array String := #[]
  -- every constant: the imported ones, then this file's
  let consts := (env.constants.map₁.fold (fun acc n c => acc.push (n, c)) #[]).toList ++ env.constants.map₂.toList
  -- R-import: what the spec imports and contains
  for i in [:mods.size] do
    let m := mods[i]!
    unless inList m specModules do continue
    for imp in env.header.moduleData[i]!.imports do
      unless inList imp.module (specModules ++ trustedLibraries) do
        errs := errs.push s!"R-import: {m} imports {imp.module}, not a spec module or a trusted library"
  -- R-axioms: no module of ours declares an axiom (native evaluation declares one in the module that uses it) or
  -- uses `sorryAx` (`sorry` with its warning off); unsafe, partial, implemented_by and extern code only in
  -- `tacticModules`, but Lean's own constructor-index shortcut (`isCtorIdxShortcut`)
  for (n, ci) in consts do
    let m := modOf n
    unless inList m ourModules do continue
    if let .axiomInfo _ := ci then errs := errs.push s!"R-axioms: {n}: axiom declared in {m}"
    if ci.getUsedConstantsAsSet.contains ``sorryAx then errs := errs.push s!"R-axioms: {n} ({m}) uses sorryAx"
    if inList m tacticModules || isCtorIdxShortcut env n ci then continue
    -- a `partial def` is an `opaque` constant (its code in `_unsafe_rec`): opaque to the kernel, it says nothing; an
    -- `initialize` (an attribute's extension, `register_simp_attr`) is one too, set when a module is loaded: allowed
    -- outside the spec
    if ci.isUnsafe || (ci matches .opaqueInfo _ && !(hasInitAttr env n && !inList m specModules))
        || (Compiler.implementedByAttr.getParam? env n).isSome || isExtern env n then
      errs := errs.push s!"R-axioms: {n} ({m}): unsafe, partial, opaque, implemented_by or extern code outside \
        tacticModules"
  -- R-complete: the claims, the glue's theorems, the proofs' theorems about spec constants
  let claims := consts.filterMap fun (n, ci) =>
    let kindOk := match ci with | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => true | _ => false
    if isSpec n && kindOk && ci.type.isProp && !autoDecl env n && !notClaims.contains n then some n else none
  let expected : NameSet := (claims ++ appliedClaims).foldl (fun s c => s.insert (`Claim ++ c)) {}
  let mut glued : Std.HashMap Expr Name := {}
  for (n, ci) in consts do
    unless modOf n == `SpecProofGlue do continue
    let .thmInfo t := ci | errs := errs.push s!"R-complete: {n} in SpecProofGlue is not a theorem"; continue
    let ok := (claimName? t.type).any fun c => `Claim ++ c == n && expected.contains n &&
      t.type.getUsedConstants.all isSpec
    unless ok do errs := errs.push s!"R-complete: {n} does not state the claim its name says"
    for a in ← liftCoreM (collectAxioms n) do
      unless stdAxioms.contains a do errs := errs.push s!"R-complete: {n} depends on axiom {a}"
    glued := glued.insert t.type n
  for c in expected do
    unless glued.values.contains c do errs := errs.push s!"R-complete: no theorem {c} in SpecProofGlue"
  let mut found : Nat := 0
  for (n, ci) in consts do
    let .thmInfo t := ci | continue
    unless (modOf n).getRoot == `Proof do continue
    let .const h _ := t.type.getAppFn | continue
    unless isSpec h && t.type.getAppArgs.all (fun a => !a.hasLooseBVars && a.getUsedConstants.all isSpec) do continue
    found := found + 1
    unless glued.contains t.type do
      errs := errs.push s!"R-complete: {n} proves {t.type}, a spec claim with no theorem in SpecProofGlue"
  -- R-module: our modules use the module system unless they import a module that does not
  let isMod : Std.HashMap Name Bool :=
    (List.range mods.size).foldl (fun s i => s.insert mods[i]! env.header.moduleData[i]!.isModule) {}
  let mut nonModules : Nat := 0
  for i in [:mods.size] do
    let m := mods[i]!
    unless inList m ourModules && !env.header.moduleData[i]!.isModule do continue
    nonModules := nonModules + 1
    if env.header.moduleData[i]!.imports.all (fun imp => isMod.getD imp.module false) then
      errs := errs.push s!"R-module: {m} is not a `module`, but all its imports are"
  -- every listed tactic module holds tactic code (unsafe, partial or elaboration-time declarations)
  let metaType (ci : ConstantInfo) : Bool := ci.type.getUsedConstants.any (·.getRoot == `Lean)
  for t in tacticModules do
    unless consts.any (fun (n, ci) => modOf n == t && (ci.isUnsafe || ci matches .opaqueInfo _ || metaType ci)) do
      errs := errs.push s!"R-axioms: tacticModules lists {t}, which holds no tactic code"
  unless errs.isEmpty do
    throwError m!"spec/proof split broken:\n{String.intercalate "\n" errs.toList}"
  -- R-unused (report only): what the claims and the spec reach in our modules
  let roots := consts.filterMap fun (n, _) =>
    if modOf n == `SpecProofGlue || isSpec n then some n else none
  let mut seen : NameSet := {}
  let mut todo := roots.toArray
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet do
      if !seen.contains c && inList (modOf c) ourModules then todo := todo.push c
  let unused := consts.filter fun (n, ci) =>
    let m := modOf n
    m.getRoot == `Proof && !inList m tacticModules && !seen.contains n && !autoDecl env n && !metaType ci
  let lines := unused.map (fun (n, _) => s!"{modOf n}\t{n}") |>.toArray.qsort (· < ·)
  let out := ((← getFileName) : System.FilePath).parent.bind (·.parent) |>.getD "." |>.join ".lake"
    |>.join "spec-proof-unused.txt"
  try IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
  catch e => logInfo m!"R-unused: could not write {out}: {e.toMessageData}"
  logInfo m!"spec/proof split: OK ({claims.length + appliedClaims.length} claims glued, {found} proofs of claims \
    in proof/, {nonModules} non-module files); R-unused: {lines.size} declarations of proof/ reached by no claim \
    or spec declaration ({out})"

#spec_proof_split

end Trust
