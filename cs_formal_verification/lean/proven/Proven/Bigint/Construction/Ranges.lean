module
public import Proven.Bigint.Construction.Values
public import Proven.Bigint.Construction.Additive
public import Proven.Bigint.Construction.ProductBounds
public import Proven.Constraints

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

theorem selected_bound (args : Arguments) (i : Fin 16) : selected args i < 65536 := by
  unfold selected
  split
  · exact product_limb_bound args i.val
  · exact additive_limb_bound args i

private theorem cast_bound (n : Nat) (bound : n < 65536) : (n : F).val < 65536 := by
  rw [ZMod.val_natCast]
  exact lt_of_le_of_lt (Nat.mod_le _ _) bound

/-- All thirty-two U16 queries range computed product and selected limbs. -/
theorem word_ranges (args : Arguments) (setup : Table F (fields 3)) (i : Fin 16) :
    ((FlatOperation.lookups (importedConstraints setup)).get ⟨i.val, by rw [lookup_count]; omega⟩).Contains
      (Verification.environment (assignment args)) ∧
    ((FlatOperation.lookups (importedConstraints setup)).get ⟨16+i.val, by rw [lookup_count]; omega⟩).Contains
      (Verification.environment (assignment args)) := by
  rw [(Shapes.range_shape setup i).1, (Shapes.range_shape setup i).2]
  constructor
  · apply Verification.range16_contains
    rw [Templates.entry_eval, high_product_value]
    change ((productLimb args (16+i.val) : F)).val < 65536
    exact cast_bound _ (product_limb_bound args (16+i.val))
  · apply Verification.range16_contains
    rw [Templates.entry_eval, selected_value]
    change ((selected args i : F)).val < 65536
    exact cast_bound _ (selected_bound args i)

end Airbender.Bigint.Construction
