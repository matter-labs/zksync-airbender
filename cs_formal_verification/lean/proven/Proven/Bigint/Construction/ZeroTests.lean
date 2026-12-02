module
public import Proven.Bigint.Construction.Additive
public import Proven.Bigint.Construction.ProductBounds

@[expose] public section
namespace Airbender.Bigint.Construction
open scoped BigOperators
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

theorem total_bound (args : Arguments) : total args ≤ 1048560 := by
  cases operation : args.operation with
  | equal =>
    simp only [total, operation]
    calc (∑ i : Fin 16, additiveLimb args i) ≤ ∑ _ : Fin 16, 65535 :=
        Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (additive_limb_bound args i))
      _ = 1048560 := by decide
  | lowProduct =>
    simp only [total, operation]
    calc (∑ i : Fin 16, productLimb args (16 + i.val)) ≤ ∑ _ : Fin 16, 65535 :=
        Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (product_limb_bound args (16 + i.val)))
      _ = 1048560 := by decide
  | add | sub | reverseSub | highProduct | copy => simp [total, operation]

theorem total_cast_zero (args : Arguments) : (total args : F) = 0 ↔ total args = 0 := by
  have fits : total args < babyBearModulus := lt_of_le_of_lt (total_bound args) (by decide)
  constructor
  · intro zero
    have value := congrArg ZMod.val zero
    rw [ZMod.val_natCast_of_lt fits] at value
    exact value
  · intro zero
    rw [zero, Nat.cast_zero]

theorem zero_product (args : Arguments) : (total args : F) * (isZero args : F) = 0 := by
  by_cases zero : total args = 0 <;> simp [isZero, zero]

theorem inverse_product (args : Arguments) : (total args : F) * (total args : F)⁻¹ + (isZero args : F) = 1 := by
  by_cases zero : total args = 0
  · simp [isZero, zero]
  · have fieldNonzero : (total args : F) ≠ 0 := fun h => zero ((total_cast_zero args).mp h)
    simp only [isZero, ite_eq_right zero, Nat.cast_zero, add_zero]
    exact mul_inv_cancel₀ fieldNonzero

theorem zero_boolean (args : Arguments) : isZero args = 0 ∨ isZero args = 1 := by
  unfold isZero
  split <;> simp

theorem zero_bound (args : Arguments) : isZero args ≤ 1 := by
  rcases zero_boolean args with zero | one <;> omega

theorem nonzero_field (args : Arguments) : ((1 - isZero args : Nat) : F) = 1 - (isZero args : F) := by
  rw [Nat.cast_sub (zero_bound args), Nat.cast_one]

theorem equal_result_field (args : Arguments) :
    (equalResult args : F) = (isZero args : F) * (1 - (additiveCarry args 16 : F)) := by
  rw [equalResult, Nat.cast_mul, Nat.cast_sub (additive_carry_boolean args 16), Nat.cast_one]

end Airbender.Bigint.Construction
