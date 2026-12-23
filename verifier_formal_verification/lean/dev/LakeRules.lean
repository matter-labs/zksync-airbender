import LakeRules.Common
import LakeRules.ClaimsToProofs
import LakeRules.OnlyTrustedImports
import LakeRules.NoAxiomsOrUnsafeCode
import LakeRules.OnlyLeanModules

/-! # The fast rules of `dev-build.sh` (not audited)

Each rule runs when `lake build` builds its file (library `LakeRules`), and a broken rule is a build error in that
file. This file imports them all and is the library's root, so `lake build` cannot pass unless every rule ran.

Nobody auditing the proofs needs to read these files. The audit is `audit-verify.sh` (`lake comparator`), and
what it trusts is listed at the top of that script. The rules predict the audit's result in seconds, and add rules
of ours that it does not have. `dev/test_lake_rules.sh` (run by hand) checks that they reject cheating.

- `LakeRules/ClaimsToProofs.lean`: every claim of the spec is named in `comparator/config.json` and proven with the
  standard axioms.
- `LakeRules/OnlyTrustedImports.lean`: `spec/` imports only spec modules and the trusted libraries.
- `LakeRules/NoAxiomsOrUnsafeCode.lean`: no added axiom, no `sorry`, and unsafe code only in the tactic modules.
- `LakeRules/OnlyLeanModules.lean`: every module of ours is a `module`, unless one of its imports is not.

`LakeRules/Common.lean` holds what two or more rules share and checks nothing. -/
