import LakeRules.Common
import LakeRules.ClaimsToProofs
import LakeRules.OnlyTrustedImports
import LakeRules.NoAxiomsOrUnsafeCode
import LakeRules.OnlyLeanModules

/-! # The rules that enforce the spec/proof split

Each rule runs when `lake build` builds its file (library `Safety`), and a broken rule is a build error in that file.
This file imports them all and is a root of `Safety`, so `lake build` cannot pass unless every rule ran. What a reader
trusts, and what a claim is: `SpecClaims.lean`. `lean/test_lake_rules.sh` (run by hand) checks that the rules reject
cheating.

- `LakeRules/ClaimsToProofs.lean`: every claim is proven in `proof/`, and every theorem of `proof/` about the spec
  states a claim.
- `LakeRules/OnlyTrustedImports.lean`: `spec/` imports only spec modules and the trusted libraries.
- `LakeRules/NoAxiomsOrUnsafeCode.lean`: no added axiom, no `sorry`, and unsafe code only in the tactic modules.
- `LakeRules/OnlyLeanModules.lean`: every module of ours is a `module`, unless one of its imports is not.

`LakeRules/Common.lean` holds what two or more rules share and checks nothing. -/
