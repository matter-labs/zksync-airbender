import LakeRules.Common
import Solution
import Machine
import Machine.SailAgreement
import Fields
import Protocol
import Proof
import Image
import ImageMop

/-! # Rule: every claim of the spec is named in `comparator/config.json` and proven with the standard axioms

Every constant of the spec whose type is `Prop` (a claim, `comparator/Challenge.lean`) is named in
`comparator/config.json`, and each theorem named there is a theorem of `comparator/Solution.lean` that states its claim
and uses only the standard axioms.
`lake comparator` (`audit-verify.sh`) checks all of this: this rule predicts it in seconds. This file imports the
solution, every module of the spec, the proofs and the images. -/

namespace Trust
open Lean Elab Command Meta

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The theorems that `comparator/config.json` names. -/
def namedClaims : Except String (Array Name) := do
  let config ← Json.parse (include_str "../../comparator/config.json")
  return (← config.getObjValAs? (Array String) "theorem_names").map String.toName

elab "#claims_to_proofs" : command => do
  let env ← getEnv
  let named ← IO.ofExcept namedClaims
  let mut errs : Array String := #[]
  -- every claim is named
  for (n, ci) in allConstants env do
    if inList (modOf env n) specModules && ci.type.isProp && !named.contains (`Claim ++ n) then
      errs := errs.push s!"ClaimsToProofs: comparator/config.json does not name the claim {n}"
  -- each named theorem is the solution's, states its claim and uses the standard axioms
  for c in named do
    let claim := c.replacePrefix `Claim .anonymous
    match env.find? c with
    | some (.thmInfo t) =>
      unless modOf env c == `Solution && t.type == .const claim [] && inList (modOf env claim) specModules do
        errs := errs.push s!"ClaimsToProofs: {c} is not a theorem of comparator/Solution.lean that states {claim}"
      for a in ← liftCoreM (collectAxioms c) do
        unless stdAxioms.contains a do
          errs := errs.push s!"ClaimsToProofs: the proof of {c} depends on axiom {a}"
    | _ => errs := errs.push s!"ClaimsToProofs: comparator/Solution.lean has no theorem {c}"
  unless errs.isEmpty do
    throwError m!"{String.intercalate "\n" errs.toList}"
  logInfo m!"LakeRules: ClaimsToProofs: OK ({named.size} claims, each named in comparator/config.json and proven in \
    comparator/Solution.lean with the standard axioms)"

#claims_to_proofs

end Trust
