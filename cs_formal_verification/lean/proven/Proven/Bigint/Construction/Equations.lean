module
public import Proven.Bigint.Construction.CoreEquations
public import Proven.Bigint.Construction.AdditiveEquations
public import Proven.Bigint.Construction.ProductEquations
public import Proven.Bigint.Construction.ResultEquations
public import Proven.Bigint.Construction.FlagEquations

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

/-- All 135 imported bigint equations hold for arbitrary operands, supported
    operations and carry bits. No source or native acceptance is assumed. -/
theorem equations (args : Arguments) (setup : Table F (fields 3)) :
    ∀ e ∈ FlatOperation.constraints (importedConstraints setup),
      e.eval (Verification.environment (assignment args)) = 0 := by
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have count : i < 135 := by simpa only [constraint_count] using bound
  by_cases header : i < 3
  · interval_cases i
    · exact execute_equation args setup
    · exact control_equation args setup
    · exact onehot_equation args setup
  by_cases additive : i < 19
  · have index : 3 + (i - 3) = i := by omega
    simpa only [index, List.get_eq_getElem] using additive_equations args setup ⟨i - 3, by omega⟩
  by_cases product : i < 51
  · have index : 19 + (i - 19) = i := by omega
    simpa only [index, List.get_eq_getElem] using multiplication_equations args setup ⟨i - 19, by omega⟩
  by_cases merged : i < 67
  · have index : 51 + (i - 51) = i := by omega
    simpa only [index, List.get_eq_getElem] using definition_equations args setup ⟨i - 51, by omega⟩
  by_cases written : i < 83
  · have index : 67 + (i - 67) = i := by omega
    simpa only [index, List.get_eq_getElem] using write_equations args setup ⟨i - 67, by omega⟩
  by_cases zero : i < 91
  · interval_cases i
    · exact sum_equation args setup
    · exact inverse_copy_equation args setup
    · exact zero_copy_equation args setup
    · exact zero_equation args setup
    · exact inverse_equation args setup
    · exact equality_equation args setup
    · exact return_equation args setup
    · exact high_equation args setup
  by_cases flags : i < 99
  · have index : 91 + (i - 91) = i := by omega
    simpa only [index, List.get_eq_getElem] using control_flag_equations args setup ⟨i - 91, by omega⟩
  by_cases carry : i < 115
  · have index : 99 + (i - 99) = i := by omega
    simpa only [index, List.get_eq_getElem] using carry_flag_equations args setup ⟨i - 99, by omega⟩
  by_cases bit : i = 115
  · subst i
    exact zero_bit_equation args setup
  · have index : 116 + (i - 116) = i := by omega
    simpa only [index, List.get_eq_getElem] using clock_flag_equations args setup ⟨i - 116, by omega⟩

end Airbender.Bigint.Construction
