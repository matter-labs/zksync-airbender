module
public import Proven.Bigint.Construction.CoreExpressions
public import Proven.Bigint.Construction.ZeroTests
public import Proven.Bigint.Construction.Values

@[expose] public section
namespace Airbender.Bigint.Construction
open scoped BigOperators
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus
attribute [local simp] nonzero_field

private theorem operation_sum_value (args : Arguments) : Core.operationSum (assignment args) = 1 := by
  unfold Core.operationSum
  rw [flag_nat_value args 0 (by decide), flag_nat_value args 1 (by decide), flag_nat_value args 2 (by decide),
    flag_nat_value args 3 (by decide), flag_nat_value args 4 (by decide), flag_nat_value args 5 (by decide),
    flag_nat_value args 7 (by decide)]
  cases operation : args.operation <;> norm_num [Operation.index, operation]

theorem execute_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨0, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  simp only [Core.execute_eval, execute_value, sub_self, mul_zero]

theorem control_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨1, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.control_eval, mask_value]
  rw [flag_nat_value args 0 (by decide), flag_nat_value args 1 (by decide), flag_nat_value args 2 (by decide),
    flag_nat_value args 3 (by decide), flag_nat_value args 4 (by decide), flag_nat_value args 5 (by decide),
    flag_nat_value args 6 (by decide), flag_nat_value args 7 (by decide)]
  cases operation : args.operation <;> cases carry : args.carry <;> norm_num [Operation.index, operation, carry]

theorem onehot_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨2, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  simp only [Core.onehot_eval, operation_sum_value, sub_self, mul_zero]

theorem sum_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨83, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.sum_eval, total_value]
  simp_rw [additive_value args, high_product_value args]
  rw [flag_nat_value args 5 (by decide), flag_nat_value args 3 (by decide)]
  cases operation : args.operation <;>
    simp only [total, Operation.index, operation, Nat.cast_sum, Nat.reduceEqDiff, ↓reduceIte] <;> ring

theorem inverse_copy_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨84, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.inverse_copy_eval, (inverse_values args).1, (inverse_values args).2, sub_self]

theorem zero_copy_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨85, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.zero_copy_eval, (zero_values args).1, (zero_values args).2, sub_self]

theorem zero_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨86, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.zero_eval, total_value, (zero_values args).2]
  exact zero_product args

theorem inverse_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨87, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.inverse_eval, total_value, (inverse_values args).2, (zero_values args).2]
  linear_combination inverse_product args

theorem equality_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨88, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.equality_eval, (zero_values args).1, last_carry_value, equal_value, equal_result_field, sub_self]

theorem return_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨89, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.return_eval, last_carry_value, (zero_values args).1, equal_value, returned_value]
  rw [flag_nat_value args 0 (by decide), flag_nat_value args 1 (by decide), flag_nat_value args 2 (by decide),
    flag_nat_value args 3 (by decide), flag_nat_value args 5 (by decide), flag_nat_value args 7 (by decide)]
  cases operation : args.operation <;> norm_num [returned, Operation.index, operation]

theorem high_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨90, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.high_eval, high_value]

theorem zero_bit_equation (args : Arguments) (setup : Table F (fields 3)) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨115, by rw [constraint_count]; decide⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Core.zero_bit_eval, (zero_values args).1]
  rcases zero_boolean args with value | value <;> norm_num [value]

end Airbender.Bigint.Construction
