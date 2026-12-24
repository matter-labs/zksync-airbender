module
public import Proven.Bigint.Construction.Values
public import Proven.Bigint.Construction.ProductBounds
public import Proven.Bigint.MultiplicationColumns

@[expose] public section
namespace Airbender.Bigint.Construction
open Arithmetic Multiplication.Proofs
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

theorem product_step (args : Arguments) (i : Nat) :
    productAccumulator args i = productLimb args i + 65536 * productCarry args (i + 1) :=
  (Nat.mod_add_div (productAccumulator args i) 65536).symm

theorem carry_field (args : Arguments) (i : Fin 31) :
    (-30720 : F) * (assignment args (163 + i.val) - assignment args (131 + i.val)) =
      (productCarry args (i.val + 1) : F) := by
  rw [accumulator_value, product_value args ⟨i.val, by omega⟩]
  have step := congrArg (fun n : Nat => (n : F)) (product_step args i.val)
  push_cast at step
  have scale : (-30720 : F) * 65536 = 1 := by decide +kernel
  calc
    (-30720 : F) * ((productAccumulator args i.val : F) - (productLimb args i.val : F)) =
        -30720 * (65536 * (productCarry args (i.val + 1) : F)) := by rw [step]; ring
    _ = (productCarry args (i.val + 1) : F) := by rw [← mul_assoc, scale, one_mul]

/-- All 32 imported multiplication equations hold for the constructed byte
    convolution, including the unsplit final column. -/
theorem multiplication_equations (args : Arguments) (setup : Table F (fields 3)) (i : Fin 32) :
    ((FlatOperation.constraints (importedConstraints setup))[19 + i.val]'(by rw [constraint_count]; omega)).eval
      (Verification.environment (assignment args)) = 0 := by
  rw [show (FlatOperation.constraints (importedConstraints setup))[19 + i.val]'(by rw [constraint_count]; omega) =
      Column.expr i.val from column_shape setup i, column_eval]
  have sources (j : Fin 16) :
      assignment args Variables.leftLimbs[j] = (left args j : F) ∧
      assignment args Variables.rightLimbs[j] = (right args j : F) := by
    rw [Shapes.left_column, Shapes.right_column]
    exact ⟨left_value args j, right_value args j⟩
  rw [column_terms_value sources (byte_values args)]
  by_cases first : i.val = 0
  · rw [first]
    change (0 : F) + (multiplicationColumn (left args) (right args) 0 : F) - assignment args 163 = 0
    have initial := accumulator_value args (0 : Fin 31)
    change assignment args 163 = (productAccumulator args 0 : F) at initial
    rw [initial]
    simp only [productAccumulator, productCarry, Nat.add_zero, zero_add, sub_self]
  · have previous : i.val - 1 < 31 := by omega
    rw [ite_eq_right first, carry_field args ⟨i.val - 1, previous⟩]
    have next : i.val - 1 + 1 = i.val := by omega
    rw [next]
    by_cases last : i.val < 31
    · simp only [Column.output, last, ↓reduceIte]
      rw [accumulator_value args ⟨i.val,last⟩]
      simp only [productAccumulator, Nat.cast_add]
      ring
    · have index : i.val = 31 := by omega
      have output : Column.output i.val = 131 + i.val := by
        rw [Column.output, ite_eq_right last]
        omega
      rw [output, product_value args i]
      have final : productLimb args i.val = productAccumulator args i.val := by
        apply Nat.mod_eq_of_lt
        simpa only [index] using product_last_bound args
      rw [final]
      simp only [productAccumulator, Nat.cast_add]
      ring

end Airbender.Bigint.Construction
