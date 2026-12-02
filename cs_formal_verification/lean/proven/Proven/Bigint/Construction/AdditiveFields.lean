module
public import Proven.Bigint.Construction.Additive
public import Proven.Bigint.Construction.Values

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

/-- The first limb uses the selected input carry; later limbs use the actual
    predecessor helper. Equality deliberately ignores the supplied carry bit. -/
theorem incoming_field (args : Arguments) (i : Fin 16) :
    (if i.val = 0 then assignment args 65 *
        (assignment args 59 + assignment args 60 + assignment args 61 + assignment args 66)
      else assignment args (82 + i.val)) = (additiveCarry args i.val : F) := by
  by_cases first : i.val = 0
  · rw [ite_eq_left first, first, input_carry_value, flag_nat_value args 0 (by decide), flag_nat_value args 1 (by decide),
      flag_nat_value args 2 (by decide), flag_nat_value args 7 (by decide)]
    cases operation : args.operation <;>
      simp [Operation.index, operation, additiveCarry, incoming, Operation.additive]
  · rw [ite_eq_right first, show 82 + i.val = 83 + (i.val - 1) by omega,
      carry_value args ⟨i.val - 1, by omega⟩, show i.val - 1 + 1 = i.val by omega]

theorem product_auxiliary_zero (args : Arguments) (product : args.operation.product = true) :
    (∀ n, additiveCarry args n = 0) ∧ ∀ i, additiveLimb args i = 0 := by
  have notAdditive : args.operation.additive = false := by
    cases operation : args.operation <;> simp_all [Operation.product, Operation.additive]
  have notSubtraction : subtracting args.operation = false := by
    cases operation : args.operation <;> simp_all [Operation.product, subtracting]
  have zeroSources (i : Fin 16) : addLeft args i = 0 ∧ addRight args i = 0 := by
    cases operation : args.operation <;> simp_all [Operation.product, addLeft, addRight]
  have carry : ∀ n, additiveCarry args n = 0 := by
    intro n
    induction n with
    | zero => simp [additiveCarry, incoming, notAdditive]
    | succ n ih =>
      simp only [additiveCarry]
      split
      · rename_i bound
        simp only [notSubtraction, Bool.false_eq_true, ↓reduceIte, (zeroSources ⟨n,bound⟩).1,
          (zeroSources ⟨n,bound⟩).2, ih, Nat.zero_add, Nat.zero_div]
      · rfl
  refine ⟨carry, ?_⟩
  intro i
  simp only [additiveLimb, notSubtraction, Bool.false_eq_true, ↓reduceIte,
    (zeroSources i).1, (zeroSources i).2, carry, Nat.zero_add, Nat.zero_mod]

end Airbender.Bigint.Construction
