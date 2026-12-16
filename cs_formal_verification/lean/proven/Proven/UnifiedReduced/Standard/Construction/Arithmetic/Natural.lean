module
public import Proven.Arithmetic.Word
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
local notation "B" => (65536 : Nat)
local notation "R" => (4294967296 : Nat)

def output (a b d : Nat) := (a + b + d) % R
def lowCount (a b d : Nat) := (a % B + b % B + d % B) / B
def highCount (a b d : Nat) := (a + b + d) / R
def first (n : Nat) := if n = 0 then 0 else 1
def second (n : Nat) := if n < 2 then 0 else 1

theorem sum_limbs (a b d : Nat) :
    a % B + b % B + d % B = output a b d % B + B * lowCount a b d ∧
      a / B + b / B + d / B + lowCount a b d = output a b d / B + B * highCount a b d := by
  have splitA := Nat.mod_add_div a B
  have splitB := Nat.mod_add_div b B
  have splitD := Nat.mod_add_div d B
  have splitSum := Nat.mod_add_div (a + b + d) R
  have splitOut := Nat.mod_add_div ((a + b + d) % R) B
  have splitLow := Nat.mod_add_div (a % B + b % B + d % B) B
  have smallOut := Nat.mod_lt ((a + b + d) % R) (by decide : 0 < B)
  have smallLow := Nat.mod_lt (a % B + b % B + d % B) (by decide : 0 < B)
  unfold output lowCount highCount
  omega

theorem double_counts (a b : Nat) (ha : a < R) (hb : b < R) :
    lowCount a b 0 < 2 ∧ highCount a b 0 < 2 := by
  have al := Nat.mod_lt a (by decide : 0 < B)
  have bl := Nat.mod_lt b (by decide : 0 < B)
  constructor
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr
    omega
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < R)).mpr
    omega

theorem triple_counts (a b d : Nat) (ha : a < R) (hb : b < R) (hd : d < R) :
    lowCount a b d < 3 ∧ highCount a b d < 3 := by
  have al := Nat.mod_lt a (by decide : 0 < B)
  have bl := Nat.mod_lt b (by decide : 0 < B)
  have dl := Nat.mod_lt d (by decide : 0 < B)
  constructor
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr
    omega
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < R)).mpr
    omega

theorem thermometer (n : Nat) (bound : n < 3) : first n + second n = n := by
  interval_cases n <;> rfl

theorem single (n : Nat) (bound : n < 2) : first n = n ∧ second n = 0 := by
  interval_cases n <;> exact ⟨rfl, rfl⟩

theorem first_bit (n : Nat) : first n = 0 ∨ first n = 1 := by
  unfold first
  split <;> simp

theorem second_bit (n : Nat) : second n = 0 ∨ second n = 1 := by
  unfold second
  split <;> simp

theorem double_limbs (a b : Nat) (ha : a < R) (hb : b < R) :
    a % B + b % B = output a b 0 % B + B * first (lowCount a b 0) ∧
      a / B + b / B + first (lowCount a b 0) = output a b 0 / B + B * first (highCount a b 0) := by
  have counts := double_counts a b ha hb
  have equations := sum_limbs a b 0
  rw [← (single _ counts.1).1, ← (single _ counts.2).1] at equations
  simpa only [Nat.zero_mod, Nat.zero_div, Nat.add_zero] using equations

theorem triple_limbs (a b d : Nat) (ha : a < R) (hb : b < R) (hd : d < R) :
    a % B + b % B + d % B = output a b d % B +
      B * (first (lowCount a b d) + second (lowCount a b d)) ∧
      a / B + b / B + d / B + first (lowCount a b d) + second (lowCount a b d) =
        output a b d / B + B * (first (highCount a b d) + second (highCount a b d)) := by
  have counts := triple_counts a b d ha hb hd
  have equations := sum_limbs a b d
  rw [← thermometer _ counts.1, ← thermometer _ counts.2] at equations
  simpa only [Nat.add_assoc] using equations

def subOutput (a b : Nat) := (a + R - b) % R
def borrowLow (a b : Nat) := if a % B < b % B then 1 else 0
def borrowHigh (a b : Nat) := if a < b then 1 else 0

theorem sub_equation (a b : Nat) (ha : a < R) (hb : b < R) :
    subOutput a b + b = a + R * borrowHigh a b := by
  have split := Nat.mod_add_div (a + R - b) R
  have small := Nat.mod_lt (a + R - b) (by decide : 0 < R)
  unfold subOutput borrowHigh
  split_ifs <;> omega

theorem sub_limbs (a b : Nat) (ha : a < R) (hb : b < R) :
    subOutput a b % B + b % B = a % B + B * borrowLow a b ∧
      subOutput a b / B + b / B + borrowLow a b = a / B + B * borrowHigh a b := by
  have whole := sub_equation a b ha hb
  have splitA := Nat.mod_add_div a B
  have splitB := Nat.mod_add_div b B
  have splitOut := Nat.mod_add_div (subOutput a b) B
  have al := Nat.mod_lt a (by decide : 0 < B)
  have bl := Nat.mod_lt b (by decide : 0 < B)
  have ol := Nat.mod_lt (subOutput a b) (by decide : 0 < B)
  unfold borrowLow
  split_ifs <;> omega

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
