import Machine
import Machine.SailAgreement
import Fields
import Protocol
import SpecClaims
/-! Prints the claims of the spec (`SpecClaims.lean`), one `Claim.<name> : <statement>` line each, for `lake
comparator`'s challenge (`comparator.sh`). It loads the spec and `SpecClaims.lean` only, never proof code; it fails if
a module of `proof/` or of the rules is loaded all the same. -/
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  if let some m := env.header.moduleNames.find? fun m => m.getRoot == `Proof || m.getRoot == `LakeRules then
    throwError "{m} is loaded: the challenge must come from the spec alone"
  for (c, e) in Trust.claims env do
    IO.println s!"{c} : {Trust.statementText e}"
