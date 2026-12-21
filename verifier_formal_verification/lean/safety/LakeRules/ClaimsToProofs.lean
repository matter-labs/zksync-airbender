import LakeRules.Common
import Machine
import Machine.SailAgreement
import Fields
import Protocol
import Proof
import Image
import ImageMop
import ExpectedOutputs

/-! # Rule: every claim is proven in `proof/`, and every theorem of `proof/` about the spec states a claim

Every claim of the spec is the statement of a theorem of `proof/` that uses only the standard axioms, and every theorem
of `proof/` whose statement is a spec constant applied to closed spec arguments states a claim.
`lake comparator` (`independent-verify.sh`) also checks the first half: every claim proven, with the standard axioms
only; it does not check the second.

A theorem of `proof/` is one of a module `Proof.*`; of several that state a claim, the first by name is checked. What a
claim is: `SpecClaims.lean`. This file imports every module of the spec, the proofs, the images and the expected
outputs, so it sees all of them. -/

namespace Trust
open Lean Elab Command Meta

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Each claim (`claims`), with the theorem of `proof/` that states it, the first by name (none if there is none). -/
def provers (env : Environment) : Array (Name × Expr × Option Name) :=
  let cs := claims env
  let stated : Std.HashSet Expr := cs.foldl (·.insert ·.2) {}
  let mods := env.header.moduleNames
  let inProof (n : Name) := (env.getModuleIdxFor? n).any fun i => mods[i.toNat]!.getRoot == `Proof
  let first : Std.HashMap Expr Name := env.constants.map₁.fold (init := {}) fun s n ci => match ci with
    | .thmInfo t => if inProof n && stated.contains t.type && (s.get? t.type).all (Name.lt n) then s.insert t.type n
        else s
    | _ => s
  cs.map fun (c, e) => (c, e, first.get? e)

elab "#claims_to_proofs" : command => do
  let env ← getEnv
  let isSpec (n : Name) : Bool := inList (modOf env n) specModules
  let mut errs : Array String := #[]
  -- each claim is the statement of a theorem of `proof/` with the standard axioms
  let provers := provers env
  for (c, e, p?) in provers do
    unless e.getUsedConstants.all isSpec do
      errs := errs.push s!"ClaimsToProofs: the claim {c} names a non-spec constant"
    let some p := p? | errs := errs.push s!"ClaimsToProofs: no theorem of proof/ states the claim {c}: {e}"; continue
    for a in ← liftCoreM (collectAxioms p) do
      unless stdAxioms.contains a do
        errs := errs.push s!"ClaimsToProofs: {p}, the proof of {c}, depends on axiom {a}"
  -- a theorem of `proof/` about spec constants states a claim
  let stated : Std.HashSet Expr := provers.foldl (·.insert ·.2.1) {}
  let mut found : Nat := 0
  for (n, ci) in allConstants env do
    let .thmInfo t := ci | continue
    unless (modOf env n).getRoot == `Proof do continue
    let .const h _ := t.type.getAppFn | continue
    unless isSpec h && t.type.getAppArgs.all (fun a => !a.hasLooseBVars && a.getUsedConstants.all isSpec) do continue
    found := found + 1
    unless stated.contains t.type do
      errs := errs.push s!"ClaimsToProofs: {n} proves {t.type}, a spec statement that is not a claim (SpecClaims.lean)"
  unless errs.isEmpty do
    throwError m!"{String.intercalate "\n" errs.toList}"
  logInfo m!"LakeRules: ClaimsToProofs: OK ({provers.size} claims, each stated by a theorem of proof/; {found} \
    theorems of proof/ state a claim)"

#claims_to_proofs

end Trust
