module
public import Proven.NonVacuous.Blake2RoundSpan.ModeValues

@[expose] public section

namespace Airbender.NonVacuous.Blake2RoundSpan

variable {p : Nat} [Fact p.Prime]

theorem assignment_state_limb (x : RowInput) {word limb : Nat} (hw : word < 8) (hl : limb < 2) :
    x.assignment (p := p) (5 + 4 * word + limb) = (RowInput.limb (x.state word) limb : Nat) := by
  rw [RowInput.assignment, RowInput.column_port x (by omega) (by omega),
    show (5 + 4 * word + limb - 5) / 4 = word by omega,
    show (5 + 4 * word + limb - 5) % 4 = limb by omega]
  simp only [RowInput.portLimb, hw, hl, ↓reduceIte]

theorem assignment_message_limb (x : RowInput) {word limb : Nat} (hw : word < 16) (hl : limb < 2) :
    x.assignment (p := p) (103 + 2 * word + limb) = (RowInput.limb (x.message word) limb : Nat) := by
  rw [RowInput.assignment, RowInput.column_message x (by omega) (by omega),
    show (103 + 2 * word + limb - 103) / 2 = word by omega,
    show (103 + 2 * word + limb - 103) % 2 = limb by omega]

theorem assignment_selected_message (x : RowInput) {word limb : Nat} (hw : word < 16) (hl : limb < 2) :
    Blake2Round.Preparation.messageLimb x.assignment word limb =
      ((RowInput.limb x.prepared.message[word] limb : Nat) : ZMod p) := by
  rw [RowInput.message_value x hw]
  rcases x.compression_cases with mode | mode
  all_goals
    rcases x.right_cases with side | side
    all_goals
      by_cases low : word < 8
      all_goals simp (disch := omega) [Blake2Round.Preparation.messageLimb,
        assignment_mode_left, assignment_mode_right, assignment_message_limb, assignment_state_limb,
        mode, side, low]

end Airbender.NonVacuous.Blake2RoundSpan
