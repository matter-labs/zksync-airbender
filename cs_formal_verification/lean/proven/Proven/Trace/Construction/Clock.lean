module
public import Proven.CircuitField
public import Human.Helpers.Context.Model

@[expose] public section
namespace Airbender.Trace.Construction.Clock
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "B" => (524288 : Nat)

/-- The native two-limb clock encoding. -/
def encode {p : Nat} (time : Nat) : ZMod p × ZMod p := (time % B, time / B)

def borrow (previous current : Nat) : Nat := if previous % B < current % B then 1 else 0

def lowDifference (previous current : Nat) : Nat :=
  previous % B + B * borrow previous current - current % B

def highDifference (previous current : Nat) : Nat :=
  previous / B + B - borrow previous current - current / B

theorem borrow_boolean (previous current : Nat) : borrow previous current = 0 ∨ borrow previous current = 1 := by
  unfold borrow
  split <;> simp

/-- Strict temporal order supplies the two actual 19-bit comparison queries. -/
theorem comparison_bounds (previous current : Nat) (earlier : previous < current) (fits : current < B*B) :
    lowDifference previous current < B ∧ highDifference previous current < B := by
  have pl := Nat.mod_lt previous (by decide : 0 < B)
  have cl := Nat.mod_lt current (by decide : 0 < B)
  have ph : previous / B < B := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (by omega)
  have ch : current / B < B := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr fits
  have pd := Nat.mod_add_div previous B
  have cd := Nat.mod_add_div current B
  unfold lowDifference highDifference borrow
  split_ifs <;> omega

theorem comparison_equations {p : Nat} (previous current : Nat)
    (earlier : previous < current) (fits : current < B*B) :
    ((previous % B : Nat) : ZMod p) - ((current % B : Nat) : ZMod p) +
        524288 * (borrow previous current : ZMod p) = (lowDifference previous current : ZMod p) ∧
      ((previous / B : Nat) : ZMod p) - ((current / B : Nat) : ZMod p) +
        524288 - (borrow previous current : ZMod p) = (highDifference previous current : ZMod p) := by
  have pl := Nat.mod_lt previous (by decide : 0 < B)
  have cl := Nat.mod_lt current (by decide : 0 < B)
  have ph : previous / B < B := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr (by omega)
  have ch : current / B < B := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr fits
  have pd := Nat.mod_add_div previous B
  have cd := Nat.mod_add_div current B
  have low : lowDifference previous current + current % B = previous % B + B * borrow previous current := by
    unfold lowDifference borrow
    split_ifs <;> omega
  have high : highDifference previous current + current / B + borrow previous current = previous / B + B := by
    unfold highDifference borrow
    split_ifs <;> omega
  have lc := congrArg (fun n : Nat => (n : ZMod p)) low
  have hc := congrArg (fun n : Nat => (n : ZMod p)) high
  push_cast at lc hc
  constructor
  · linear_combination -lc
  · linear_combination -hc

theorem decode_encode {p : Nat} [CircuitField p] (time : Nat) (fits : time < B*B) :
    timeOfPair (encode (p := p) time) = ⟨time % B, time / B⟩ := by
  have capacity : B < p := lt_trans (by decide : B < 2^30) CircuitField.limbCapacity
  have low : time % B < p := lt_trans (Nat.mod_lt time (by decide)) capacity
  have high : time / B < p := lt_trans ((Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr fits) capacity
  simp [timeOfPair, encode, ZMod.val_natCast_of_lt low, ZMod.val_natCast_of_lt high]

theorem encode_bounded {p : Nat} [CircuitField p] (time : Nat) (fits : time < B*B) :
    (timeOfPair (encode (p := p) time)).Bounded := by
  rw [decode_encode time fits]
  exact ⟨Nat.mod_lt _ (by decide), (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr fits⟩

/-- Four-tick CPU alignment keeps all three in-row access clocks in the same limb. -/
theorem access_no_carry (time offset : Nat) (aligned : time % 4 = 0) (small : offset < 4) :
    (time + offset) % B = time % B + offset ∧ (time + offset) / B = time / B := by
  have quotient := Nat.mod_add_div time B
  have low := Nat.mod_lt time (by decide : 0 < B)
  have alignedLow : time % B % 4 = 0 := by omega
  have next := Nat.mod_add_div (time + offset) B
  have nextLow := Nat.mod_lt (time + offset) (by decide : 0 < B)
  omega

end Airbender.Trace.Construction.Clock
