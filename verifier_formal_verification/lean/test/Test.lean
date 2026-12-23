import Test.Proof.Machine.Images
import Test.Proof.Machine.Delegations
import Test.Proof.Machine.Keccak
import Test.Proof.Fields.Checks
import Test.Proof.Protocol.Alg01b_TerminalStatement
import Test.Proof.Protocol.BabyBear
import Test.Proof.Protocol.Proth120
import Test.Proof.Protocol.Proth120Absorb
import Test.Proof.Protocol.Proth120Draw
import Test.Proof.Protocol.Proth120Pow
import LakeRules.Common

/-! # The tests: known answers for the spec (not audited)

Test vectors: the hand-written definitions of `spec/` give the answers of Airbender's Rust on sample inputs. A double
check of the spec, not part of it. Run by `lake test` (`dev-build.sh`), which builds this file.

A check is a constant `X` of a file of `test/` whose type is `Prop`: `def X : Prop := …`. The loop below fails unless a
theorem of `test/` states each check, `theorem x : X`, and uses only Lean's standard axioms. This file is not a
`module`: a `module` sees the theorems it imports as axioms, without their proofs. -/

open Lean Elab Command

run_cmd
  let env ← getEnv
  let tests := (Trust.allConstants env).filter fun (n, _) => (`Test).isPrefixOf (Trust.modOf env n)
  let checks := tests.filter (·.2.type.isProp)
  for (X, _) in checks do
    let proofs := tests.filter fun (_, info) => info matches .thmInfo _ && info.type == .const X []
    if proofs.isEmpty then throwError "Test: no theorem of test/ states {X}"
    for (thm, _) in proofs do
      for a in ← liftCoreM (collectAxioms thm) do
        unless [``propext, ``Quot.sound, ``Classical.choice].contains a do
          throwError "Test: the proof {thm} of {X} uses more than the standard axioms: {a}"
  logInfo m!"Test: OK ({checks.length} checks, each proven with the standard axioms)"
