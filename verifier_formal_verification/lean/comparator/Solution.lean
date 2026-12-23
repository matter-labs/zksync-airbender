import Lean
import Machine
import Machine.SailAgreement
import Fields
import Protocol
import Proof

/-! # The proofs `lake comparator` checks (not audited)

Proves each theorem that `config.json` names, `Claim.X : X`, by the theorem of `proof/` that states `X` (the first by
name, if several do). Nobody needs to read this file: `lake comparator` (`audit-verify.sh`) checks each of these
theorems against its statement in `Challenge.lean`, and a mistake here can only make that check fail. -/

open Lean Elab Command

run_cmd
  let env ← getEnv
  let config ← IO.ofExcept (Json.parse (include_str "config.json"))
  let named ← IO.ofExcept (config.getObjValAs? (Array String) "theorem_names")
  -- a constant `X` ↦ the first theorem of `proof/` (a module `Proof.*`) whose statement is `X`
  let mut proofOf : Std.HashMap Name Name := {}
  for (thm, info) in env.constants.map₁ do
    let .thmInfo _ := info | continue
    let .const X _ := info.type | continue
    let some i := env.getModuleIdxFor? thm | continue
    if env.header.moduleNames[i]!.getRoot == `Proof && !isPrivateName thm && (proofOf.get? X).all (thm.lt ·) then
      proofOf := proofOf.insert X thm
  for n in named do
    let X := n.toName.replacePrefix `Claim .anonymous
    let some thm := proofOf.get? X | throwError "no theorem of proof/ states {X}"
    elabCommand (← `(theorem $(mkIdent n.toName) : $(mkIdent X) := $(mkIdent thm)))
