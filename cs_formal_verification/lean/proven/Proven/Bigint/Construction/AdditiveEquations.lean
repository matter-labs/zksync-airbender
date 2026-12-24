module
public import Proven.Bigint.Construction.AdditiveFields

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

private theorem step_field (args : Arguments) (i : Fin 16) :
    if subtracting args.operation then
      (additiveLimb args i : F) + (addRight args i : F) + (additiveCarry args i.val : F) =
        (addLeft args i : F) + 65536 * (additiveCarry args (i.val + 1) : F)
    else (addLeft args i : F) + (addRight args i : F) + (additiveCarry args i.val : F) =
      (additiveLimb args i : F) + 65536 * (additiveCarry args (i.val + 1) : F) := by
  have step := additive_step args i
  by_cases subtraction : subtracting args.operation = true
  · rw [ite_eq_left subtraction] at step ⊢
    have field := congrArg (fun n : Nat => (n : F)) step
    push_cast at field
    exact field
  · rw [ite_eq_right subtraction] at step ⊢
    have field := congrArg (fun n : Nat => (n : F)) step
    push_cast at field
    exact field

/-- Every actual additive auxiliary gate is satisfied by its chosen U16
    result and Boolean carry, including the zero auxiliaries on product rows. -/
theorem additive_equations (args : Arguments) (setup : Table F (fields 3)) (i : Fin 16) :
    ((FlatOperation.constraints (importedConstraints setup))[3 + i.val]'(by rw [constraint_count]; omega)).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [show (FlatOperation.constraints (importedConstraints setup))[3 + i.val]'(by rw [constraint_count]; omega) =
      Shapes.stepExpr i.val from (Shapes.limb_shapes setup i).1, Shapes.step_eval]
  rw [left_value args i, right_value args i, additive_value args i, carry_value args i, incoming_field args i]
  rw [flag_nat_value args 0 (by decide), flag_nat_value args 1 (by decide), flag_nat_value args 2 (by decide),
    flag_nat_value args 5 (by decide), flag_nat_value args 7 (by decide)]
  have step := step_field args i
  cases operation : args.operation with
  | add | sub | reverseSub | equal | copy =>
    norm_num [Operation.index, subtracting, addLeft, addRight, operation] at step ⊢
    linear_combination step
  | lowProduct | highProduct =>
    have zero := (product_auxiliary_zero args (by simp [Operation.product, operation])).2 i
    rw [zero] at step
    norm_num [Operation.index, subtracting, addLeft, addRight, operation] at step ⊢
    linear_combination step

end Airbender.Bigint.Construction
