import LakeRules.ClaimsToProofs
/-! Prints each claim with its proof, one `Claim.<name> : <statement> := <theorem of proof/>` line each: the theorem
`LakeRules/ClaimsToProofs.lean` checks, for `lake comparator`'s solution (`comparator.sh`). -/
open Lean in
#eval show CoreM Unit from do
  for (c, e, p?) in Trust.provers (← getEnv) do
    let some p := p? | throwError "no theorem of proof/ states the claim {c}"
    IO.println s!"{c} : {Trust.statementText e} := {p}"
