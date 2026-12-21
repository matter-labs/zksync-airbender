module
public import Lean

public section

/-! # The trust statement, and the claims of the spec

This file says what a reader of the spec must trust and what a claim of the spec is. The rules that enforce the split
between `spec/` (read by a human) and `proof/` (checked by the kernel, not read) are the files of `LakeRules/`, listed
in `LakeRules.lean`: each runs when `lake build` builds it (library `Safety`), and a broken rule is a build error in
that file. Each rule file imports every module of the spec, the proofs, the images and the expected outputs, so it
sees all of them, and `LakeRules/NoAxiomsOrUnsafeCode.lean` imports the other rule files too; no rule sees the
executable's root, the generators' scripts or the unused-code report (`budget_unused.lean`).

What the final theorems claim is stated in `spec/` (its fields: item 7), in terms of the libraries listed below. A
reader trusts:

1. **Lean**: the Lean 4 kernel (the toolchain pinned in `lean-toolchain`) and its three standard axioms `propext`,
   `Classical.choice`, `Quot.sound`. Every claim's proof uses only these (`LakeRules/ClaimsToProofs.lean`), no module
   uses `sorry` (`-E hasSorry` in `lakefile.toml`) and no module has a warning (`warningAsError`). `verify.sh` fails
   if a Lean source of ours names the option or the function that add a declaration without the kernel, turns off
   the `sorry` warning or evaluates natively (in an `example`), if an executable, generator or report of ours
   declares an axiom or holds `sorry` or unsafe code, and if `spec/` has a command, macro or elaborator (text
   searches, step 4: nothing in the environment shows these). `independent-verify.sh` re-checks every claim and all
   it uses with `lake comparator` (Lean's kernel and external kernels), by hand every few months at most;
   declarations no claim uses are checked by the build's kernel only.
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
   imports. `tools/kat` prints them (`cargo run -- expected`; `verify.sh` fails on a difference) from runs of
   the binaries and of the delegation instructions on Airbender's VM (`riscv_transpiler`) and from Airbender's crates,
   not from the Lean spec; the file's header says how each was produced (three bigint answers are by hand). A wrong
   value makes its claim false, so it cannot be proven.

Proof-search code (tactics) may evaluate terms with `unsafe` code or loop with `partial` functions. It is not trusted:
the kernel re-checks everything it produces. It lives in the modules listed in `tacticModules`
(`LakeRules/NoAxiomsOrUnsafeCode.lean`).

A *claim* is a constant of a spec module that is a definition or an inductive type (a `class` too) of type `Prop`,
without parameters, unless listed in `notClaims`; or a spec predicate applied to closed arguments, listed in
`appliedClaims`. The list of claims (`claims` below) is read by the rule `LakeRules/ClaimsToProofs.lean` and by the
generator of `lake comparator`'s challenge (`gen/comparator.sh`). This file imports only Lean, so the challenge's list
of claims is computed in an environment that holds the spec and no proof. -/

namespace Trust
open Lean Meta

/-- The libraries `spec/` imports and its statements are stated in (module name prefixes), besides `spec/`
itself. -/
def trustedLibraries : List Name :=
  [`Init, `Mathlib, `SailRV32, `Sail, `Image, `ImageMop, `ExpectedOutputs]

/-- The spec's own modules (module name prefixes). -/
def specModules : List Name := [`Machine, `Protocol, `Fields]

/-- Definitions of type `Prop` without parameters in the spec that are not claims (none so far). -/
def notClaims : List Name := []

/-- Claims that are a spec predicate applied to closed arguments: the predicate, then each argument (a constant). -/
def appliedClaims : List (Name × List Name) := [(`Airbender.MachineChecks, [`RV.RomGeometry.regular])]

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

/-- The claims of the spec, sorted by name: each its name `Claim.<constant>` (an applied claim: then the last
component of each argument) and its statement. A *claim* is a constant of a spec module that is a definition or an
inductive type (a `class` too) of type `Prop`, without parameters, unless listed in `notClaims`; or one of
`appliedClaims`. -/
def claims (env : Environment) : Array (Name × Expr) :=
  let mods := env.header.moduleNames
  let isSpec (n : Name) := (env.getModuleIdxFor? n).any fun i => inList mods[i.toNat]! specModules
  let plain := env.constants.map₁.fold (init := #[]) fun acc n ci =>
    let kindOk := match ci with | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => true | _ => false
    if isSpec n && kindOk && ci.type.isProp && !autoDecl env n && !notClaims.contains n then
      acc.push (`Claim ++ n, Expr.const n (ci.levelParams.map .param))
    else acc
  let applied := appliedClaims.toArray.map fun (h, args) =>
    (args.foldl (fun c a => .str c a.getString!) (`Claim ++ h), mkAppN (.const h []) (args.toArray.map (.const · [])))
  (plain ++ applied).qsort (·.1.lt ·.1)

/-- A claim's statement as Lean source, with full names (a constant, or `@` a constant applied to constants). -/
def statementText (e : Expr) : String :=
  let name : Expr → String | .const n _ => n.toString | _ => "?"
  if e.getAppNumArgs == 0 then name e else " ".intercalate (("@" ++ name e.getAppFn) :: e.getAppArgs.toList.map name)

end Trust
