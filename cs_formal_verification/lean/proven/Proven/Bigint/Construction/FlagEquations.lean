module
public import Proven.Bigint.Construction.Values
public import Proven.Bigint.Construction.Additive
public import Proven.NonVacuous.ClockCompleteness

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

theorem control_flag_equations (args : Arguments) (setup : Table F (fields 3)) (i : Fin 8) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨91 + i.val, by rw [constraint_count]; omega⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Shapes.control_shape]
  have value := flag_value args i
  by_cases carry : i.val = 6
  · rw [ite_eq_left carry] at value
    exact NonVacuous.flag_eval value (by cases args.carry <;> decide)
  · rw [ite_eq_right carry] at value
    split at value
    · exact NonVacuous.flag_eval (n := 1) value (by decide)
    · exact NonVacuous.flag_eval (n := 0) value (by decide)

theorem carry_flag_equations (args : Arguments) (setup : Table F (fields 3)) (i : Fin 16) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨99 + i.val, by rw [constraint_count]; omega⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [Shapes.carry_shape]
  exact NonVacuous.flag_eval (carry_value args i) (additive_carry_boolean args (i.val + 1))

private theorem clock_shape (setup : Table F (fields 3)) (i : Fin 19) :
    (FlatOperation.constraints (importedConstraints setup)).get ⟨116 + i.val, by rw [constraint_count]; omega⟩ =
      Templates.flag (218 + 3 * i.val) := by
  fin_cases i <;> op_index

theorem clock_flag_equations (args : Arguments) (setup : Table F (fields 3)) (i : Fin 19) :
    ((FlatOperation.constraints (importedConstraints setup)).get ⟨116 + i.val, by rw [constraint_count]; omega⟩).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [clock_shape]
  apply NonVacuous.flag_eval (previous_values args i).2.2
  rcases Trace.Construction.Clock.borrow_boolean (args.previous i) (args.time + 2) with zero | one <;> omega

end Airbender.Bigint.Construction
