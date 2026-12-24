module
public import Proven.AddSub.Modular.RVArithmetic
public import Proven.Arithmetic.Lemmas

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.Construction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

local notation "P" => babyBearModulus
local notation "R" => (4294967296 : Nat)
local notation "Inner" => ZMod babyBearModulus

/-- The witness starts with the guest result, independently of either host circuit. -/
def output (op : Opcode) (a b old : BitVec 32) : Nat := (arithmeticResult op a b old).val

theorem output_bound (op : Opcode) (a b old : BitVec 32) : output op a b old < P :=
  ZMod.val_lt _

theorem output_rv (op : Opcode) (a b old : BitVec 32) :
    BitVec.ofNat 32 (output op a b old) = RV.mopVal op.rvOp a b old :=
  arithmeticResult_rv op a b old

/-- Subtraction uses three moduli so its dividend is nonnegative for every RV32 word. -/
def linearDividend (op : Opcode) (a b : BitVec 32) : Nat :=
  if op = .sub then a.toNat + 3 * P - b.toNat else a.toNat + b.toNat

theorem linear_remainder (op : Opcode) (a b old : BitVec 32) (linear : op = .add ∨ op = .sub) :
    linearDividend op a b % P = output op a b old := by
  have subtraction : b.toNat ≤ a.toNat + 3 * P := by
    have := b.isLt
    change b.toNat < 4294967296 at this
    unfold babyBearModulus
    omega
  rcases linear with rfl | rfl
  · simp [linearDividend, output, arithmeticResult, ZMod.val_add, ZMod.val_natCast, Nat.add_mod]
  · have equation : ((linearDividend .sub a b : Nat) : Inner) = arithmeticResult .sub a b old := by
      simp only [linearDividend, ↓reduceIte, arithmeticResult]
      rw [Nat.cast_sub subtraction]
      simp
    simpa only [ZMod.val_natCast, output] using congrArg ZMod.val equation

theorem linear_quotient_bound (op : Opcode) (a b : BitVec 32) : linearDividend op a b / P < 8 := by
  have ha := a.isLt
  have hb := b.isLt
  change a.toNat < 4294967296 at ha
  change b.toNat < 4294967296 at hb
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < P)).mpr
  dsimp only [linearDividend]
  split <;> unfold babyBearModulus <;> omega

theorem linear_equation (op : Opcode) (a b old : BitVec 32) (linear : op = .add ∨ op = .sub) :
    linearDividend op a b = output op a b old + P * (linearDividend op a b / P) := by
  rw [← linear_remainder op a b old linear]
  exact (Nat.mod_add_div _ _).symm

/-- The positive dividend of the 35-bit multiplication quotient. FMA adds the old
    destination before Montgomery reduction; arbitrary bounded RV32 inputs are allowed. -/
def productDividend (op : Opcode) (a b old : BitVec 32) : Nat :=
  a.toNat * b.toNat + R * (if op = .fma then old.toNat else 0) + R * P -
    R * output op a b old

private theorem product_lower (op : Opcode) (a b old : BitVec 32) :
    R * output op a b old ≤ a.toNat * b.toNat + R * (if op = .fma then old.toNat else 0) + R * P := by
  have bound := Nat.mul_le_mul_left R (output_bound op a b old).le
  omega

private theorem product_residue (op : Opcode) (a b old : BitVec 32)
    (product : op = .mul ∨ op = .fma) :
    ((output op a b old : Nat) : Inner) * R =
      (a.toNat : Inner) * b.toNat + R * (if op = .fma then (old.toNat : Inner) else 0) := by
  have inverse : (R : Inner)⁻¹ * R = 1 := inv_mul_cancel₀ (by decide +kernel)
  have cast : ((output op a b old : Nat) : Inner) = arithmeticResult op a b old := ZMod.natCast_zmod_val _
  rw [cast]
  rcases product with rfl | rfl <;> simp only [arithmeticResult, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
  · linear_combination (a.toNat : Inner) * b.toNat * inverse
  · linear_combination (a.toNat : Inner) * b.toNat * inverse

theorem product_divisible (op : Opcode) (a b old : BitVec 32) (product : op = .mul ∨ op = .fma) :
    P ∣ productDividend op a b old := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [productDividend, Nat.cast_sub (product_lower op a b old)]
  push_cast
  have equation := product_residue op a b old product
  have zero : (P : Inner) = 0 := ZMod.natCast_self P
  rcases product with rfl | rfl <;>
    simp only [reduceCtorEq, ↓reduceIte, mul_zero, add_zero, zero] at equation ⊢
  all_goals linear_combination -equation

theorem product_quotient_bound (op : Opcode) (a b old : BitVec 32) :
    productDividend op a b old / P < 8 * R := by
  have ha := a.isLt
  have hb := b.isLt
  have hd := old.isLt
  change a.toNat < R at ha
  change b.toNat < R at hb
  change old.toNat < R at hd
  have ab : a.toNat * b.toNat ≤ R * R := Nat.mul_le_mul ha.le hb.le
  have used : (if op = .fma then old.toNat else 0) ≤ R := by split <;> omega
  have previous := Nat.mul_le_mul_left R used
  have capacity : 2 * R * R + R * P < 8 * R * P := by decide
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < P)).mpr
  unfold productDividend
  omega

theorem product_equation (op : Opcode) (a b old : BitVec 32) (product : op = .mul ∨ op = .fma) :
    a.toNat * b.toNat + R * (if op = .fma then old.toNat else 0) + R * P =
      P * (productDividend op a b old / P) + R * output op a b old := by
  have exactDivision := Nat.mul_div_cancel' (product_divisible op a b old product)
  have lower := product_lower op a b old
  unfold productDividend at exactDivision ⊢
  omega

end Airbender.UnifiedReduced.Modular.Construction
