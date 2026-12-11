module
public import Proven.UnifiedReduced.Modular.Construction
public import Proven.UnifiedReduced.Standard.Artifact
public import Proven.UnifiedReduced.Proth120.Witness
public import Proven.CircuitField
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.Construction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

local notation "P" => babyBearModulus
local notation "B" => (65536 : Nat)
local notation "R" => (4294967296 : Nat)

/-- Native quotient representation, shared by both host fields. -/
def quotient (op : Opcode) (a b old : BitVec 32) : Nat :=
  match op with
  | .add | .sub => linearDividend op a b / P
  | .mul | .fma => productDividend op a b old / P

def quotientHigh (op : Opcode) (a b old : BitVec 32) : Nat :=
  match op with
  | .add | .sub => quotient op a b old
  | .mul | .fma => quotient op a b old / R

def quotientLow (op : Opcode) (a b old : BitVec 32) : Nat :=
  match op with
  | .add | .sub => 0
  | .mul | .fma => quotient op a b old % R

theorem quotientHigh_bound (op : Opcode) (a b old : BitVec 32) : quotientHigh op a b old < 8 := by
  cases op
  · exact linear_quotient_bound .add a b
  · exact linear_quotient_bound .sub a b
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < R)).mpr
    exact product_quotient_bound .mul a b old
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < R)).mpr
    exact product_quotient_bound .fma a b old

theorem quotientLow_bound (op : Opcode) (a b old : BitVec 32) : quotientLow op a b old < R := by
  cases op <;> first | exact Nat.mod_lt _ (by decide) | change 0 < R; decide

def borrow (out : Nat) : Nat := if out % B = 0 then 1 else 0

/-- A complete logical modular row at PC zero and clock four, with architectural
    register indices 1, 2, 3. Every remaining helper column has an explicit value. -/
def assignment {p : Nat} (op : Opcode) (a b old : BitVec 32) (v : Nat) : ZMod p :=
  if v = op.selector + 1 then 1 else
  let out := output op a b old
  let high := quotientHigh op a b old
  let low := quotientLow op a b old
  match v with
  | 2 | 30 => 4
  | 4 | 5 | 52 | 123 | 124 | 125 => 1
  | 6 | 38 => 2
  | 7 | 44 => 3
  | 32 => 8
  | 36 => (a.toNat % B : Nat) | 37 => (a.toNat / B : Nat)
  | 42 => (b.toNat % B : Nat) | 43 => (b.toNat / B : Nat)
  | 48 => (old.toNat % B : Nat) | 49 => (old.toNat / B : Nat)
  | 50 => (out % B : Nat) | 51 => (out / B : Nat)
  | 53 => (borrow out : Nat)
  | 54 => (high % 2 : Nat) | 55 => (high / 2 % 2 : Nat) | 56 => (high / 4 % 2 : Nat)
  | 57 => (low % B : Nat) | 58 => (low / B : Nat)
  | 74 => (out % B + B * borrow out - 1 : Nat)
  | 75 => (out / B + 34816 - borrow out : Nat)
  | 78 => if op = .mul ∨ op = .fma then (out : Nat) else
      (a.toNat : ZMod p) * b.toNat * (4294967296 : ZMod p)⁻¹ + P
  | _ => 0

theorem limbs {p : Nat} (n : Nat) :
    ((n % B : Nat) : ZMod p) + 65536 * ((n / B : Nat) : ZMod p) = (n : ZMod p) := by
  have h := congrArg (fun n : Nat => (n : ZMod p)) (Nat.mod_add_div n B)
  push_cast at h
  exact h

theorem bitpack {p : Nat} (n : Nat) (bound : n < 8) :
    ((n % 2 : Nat) : ZMod p) + 2 * ((n / 2 % 2 : Nat) : ZMod p) +
      4 * ((n / 4 % 2 : Nat) : ZMod p) = (n : ZMod p) := by
  interval_cases n <;> norm_num

theorem comparison (out : Nat) {p : Nat} :
    1 - ((out % B : Nat) : ZMod p) - 65536 * (borrow out : ZMod p) +
        ((out % B + B * borrow out - 1 : Nat) : ZMod p) = 0 ∧
      30720 - ((out / B : Nat) : ZMod p) - 65536 + (borrow out : ZMod p) +
        ((out / B + 34816 - borrow out : Nat) : ZMod p) = 0 := by
  have nonnegative : 1 ≤ out % B + B * borrow out := by unfold borrow; split <;> omega
  have high : borrow out ≤ out / B + 34816 := by unfold borrow; split <;> omega
  rw [Nat.cast_sub nonnegative, Nat.cast_sub high]
  push_cast
  constructor <;> ring

theorem bit {p : Nat} (n : Nat) :
    ((n % 2 : Nat) : ZMod p) = 0 ∨ ((n % 2 : Nat) : ZMod p) + -1 = 0 := by
  have bound := Nat.mod_lt n (by decide : 0 < 2)
  have cases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases cases with h | h <;> simp [h]

theorem borrow_bit {p : Nat} (n : Nat) :
    (borrow n : ZMod p) = 0 ∨ (borrow n : ZMod p) + -1 = 0 := by
  unfold borrow
  split <;> norm_num

theorem add_quotient {p : Nat} (a b old : BitVec 32) :
    (a.toNat : ZMod p) + b.toNat = (output .add a b old : ZMod p) +
      (P : ZMod p) * (quotientHigh .add a b old : ZMod p) := by
  have h := congrArg (fun n : Nat => (n : ZMod p)) (linear_equation .add a b old (Or.inl rfl))
  simpa [linearDividend, quotientHigh, quotient] using h

theorem sub_quotient {p : Nat} (a b old : BitVec 32) :
    (a.toNat : ZMod p) + 3 * P = (b.toNat : ZMod p) + (output .sub a b old : ZMod p) +
      (P : ZMod p) * (quotientHigh .sub a b old : ZMod p) := by
  have hb := b.isLt
  change b.toNat < R at hb
  have lower : b.toNat ≤ a.toNat + 3 * P := by unfold babyBearModulus; omega
  have equation := linear_equation .sub a b old (Or.inr rfl)
  change a.toNat + 3 * P - b.toNat = _ at equation
  have natural : a.toNat + 3 * P = b.toNat + output .sub a b old +
      P * (quotientHigh .sub a b old) := by
    change a.toNat + 3 * P = b.toNat + output .sub a b old + P * (linearDividend .sub a b / P)
    omega
  have h := congrArg (fun n : Nat => (n : ZMod p)) natural
  push_cast at h
  exact h

theorem quotient_recompose {p : Nat} (op : Opcode) (a b old : BitVec 32)
    (product : op = .mul ∨ op = .fma) :
    (quotientLow op a b old : ZMod p) + 4294967296 * (quotientHigh op a b old : ZMod p) =
      (quotient op a b old : ZMod p) := by
  have h := congrArg (fun n : Nat => (n : ZMod p)) (Nat.mod_add_div (quotient op a b old) R)
  rcases product with rfl | rfl <;> simpa [quotientLow, quotientHigh] using h

theorem product_quotient {p : Nat} (op : Opcode) (a b old : BitVec 32)
    (product : op = .mul ∨ op = .fma) :
    (a.toNat : ZMod p) * b.toNat + 4294967296 * (if op = .fma then (old.toNat : ZMod p) else 0) +
      4294967296 * P = (P : ZMod p) *
        ((quotientLow op a b old : ZMod p) + 4294967296 * (quotientHigh op a b old : ZMod p)) +
      4294967296 * (output op a b old : ZMod p) := by
  rw [quotient_recompose op a b old product]
  have h := congrArg (fun n : Nat => (n : ZMod p)) (product_equation op a b old product)
  rcases product with rfl | rfl <;> simpa [quotient] using h

end Airbender.UnifiedReduced.Modular.Construction
