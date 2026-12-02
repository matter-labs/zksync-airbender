module
public import Proven.NonVacuous.Blake2RoundSpan.PreparedValues

@[expose] public section

namespace Airbender.NonVacuous.Blake2RoundSpan

variable {p : Nat} [Fact p.Prime]

theorem assignment_round_bit (x : RowInput) {r : Nat} (bound : r < 10) :
    x.assignment (p := p) (142 + r) = if r = x.round.val then 1 else 0 := by
  rw [RowInput.assignment, RowInput.column_bits x (by omega) (by omega)]
  simp only [show ¬142 + r = 139 by omega, show ¬142 + r = 140 by omega,
    show ¬142 + r = 141 by omega, ↓reduceIte, Nat.add_left_cancel_iff]
  split <;> simp

theorem assignment_mode_left (x : RowInput) :
    x.assignment (p := p) 203 = (x.compressionBit * (1 - x.rightBit) : Nat) := by
  rw [RowInput.assignment, RowInput.column_products x (by decide) (by decide)]
  simp [RowInput.modeProduct]

theorem assignment_mode_right (x : RowInput) :
    x.assignment (p := p) 202 = (x.compressionBit * x.rightBit : Nat) := by
  rw [RowInput.assignment, RowInput.column_products x (by decide) (by decide)]
  simp [RowInput.modeProduct]

theorem assignment_products (x : RowInput) {r : Nat} (bound : r < 10) :
    x.assignment (p := p) (204 + r) = x.assignment (142 + r) * x.assignment 203 ∧
    x.assignment (p := p) (214 + r) = x.assignment (142 + r) * x.assignment 202 := by
  rw [assignment_round_bit x bound, assignment_mode_left, assignment_mode_right]
  simp only [RowInput.assignment, RowInput.column_products x (n := 204 + r) (by omega) (by omega),
    RowInput.column_products x (n := 214 + r) (by omega) (by omega)]
  have left : x.modeProduct (204 + r) = if r = x.round.val then x.compressionBit * (1 - x.rightBit) else 0 := by
    unfold RowInput.modeProduct
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Nat.add_left_cancel_iff]
  have right : x.modeProduct (214 + r) = if r = x.round.val then x.compressionBit * x.rightBit else 0 := by
    unfold RowInput.modeProduct
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Nat.add_left_cancel_iff]
  rw [left, right]
  by_cases same : r = x.round.val
  all_goals simp only [same, ↓reduceIte, Nat.cast_zero, one_mul, zero_mul, and_self]

end Airbender.NonVacuous.Blake2RoundSpan
