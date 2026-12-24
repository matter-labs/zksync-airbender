module
public import Proven.Bigint.Construction.ProductBounds
public import Proven.Bigint.MultiplicationRanges
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Bigint.Construction
open Multiplication.Proofs
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

private theorem limits_checked : (List.finRange 31).all (fun i => decide
    (maximumCarry (i.val + 1) < rangeLimit (carryTag i))) = true := by kernel_rfl

/-- Exact per-column lookup capacities, including the narrow end columns,
    follow from the checked maximal-byte convolution. -/
theorem product_carry_bound (args : Arguments) (i : Fin 31) :
    productCarry args (i.val + 1) < rangeLimit (carryTag i) := by
  have small := of_decide_eq_true (List.all_eq_true.mp limits_checked i (List.mem_finRange _))
  exact lt_of_le_of_lt (product_carry_le args (i.val + 1) (by omega)) small

theorem accumulator_in_field (args : Arguments) (i : Fin 32) :
    ((productAccumulator args i.val : ZMod babyBearModulus)).val = productAccumulator args i.val :=
  ZMod.val_natCast_of_lt (lt_of_le_of_lt (product_accumulator_bound args i) (by decide))

theorem product_limb_in_field (args : Arguments) (i : Nat) :
    ((productLimb args i : ZMod babyBearModulus)).val = productLimb args i :=
  ZMod.val_natCast_of_lt (lt_trans (product_limb_bound args i) (by decide))

end Airbender.Bigint.Construction
