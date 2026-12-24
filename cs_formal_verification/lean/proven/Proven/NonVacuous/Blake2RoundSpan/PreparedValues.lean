module
public import Proven.NonVacuous.Blake2RoundSpan.Honest
public import Proven.Blake2Round.PreparationBase

@[expose] public section

namespace Airbender.NonVacuous.Blake2RoundSpan.RowInput
open Arithmetic
open Blake2Round.Preparation

variable (x : RowInput)

theorem compression_cases : x.compressionBit = 0 ∨ x.compressionBit = 1 := by
  have := x.flags.isLt
  unfold compressionBit
  omega

theorem right_cases : x.rightBit = 0 ∨ x.rightBit = 1 := by
  unfold rightBit
  omega

theorem chaining_value {i : Nat} (bound : i < 8) :
    x.chaining i = if x.compressionBit = 1 then configuredIV[i] else x.state i := by
  rcases x.compression_cases with mode | mode
  all_goals simp [chaining, prepared, step, preparationInput, bound, mode]

theorem lane_value {i : Nat} (bound : i < 16) :
    x.lane i = if x.round.val = 0 then
      if low : i < 8 then x.chaining i else
        if x.compressionBit = 1 then compressionIV[i - 8]
        else ((iv.set 4 (x.extended 12)).set 6 (x.extended 14))[i - 8]
    else x.extended i := by
  rcases x.compression_cases with mode | mode
  all_goals
    by_cases first : x.round.val = 0
    all_goals
      by_cases low : i < 8
      all_goals simp [lane, chaining, prepared, step, preparationInput, bound, mode, first, low,
        Blake2Round.Preparation.Proofs.get_append8]

theorem message_value {i : Nat} (bound : i < 16) :
    x.prepared.message[i] = if x.compressionBit = 1 then
      if x.rightBit = 1 then (if i < 8 then x.message i else x.state (i - 8))
      else (if i < 8 then x.state i else x.message (i - 8))
    else x.message i := by
  rcases x.compression_cases with mode | mode
  all_goals
    rcases x.right_cases with side | side
    all_goals
      simp only [prepared, step, preparationInput, mode, side, Nat.reduceBEq,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff]
      first
      | simp only [Vector.getElem_ofFn]
      | rw [Blake2Round.Preparation.Proofs.get_path_left _ _ i bound]
        split <;> simp only [Vector.getElem_ofFn]
      | rw [Blake2Round.Preparation.Proofs.get_path_right _ _ i bound]
        split <;> simp only [Vector.getElem_ofFn]

end Airbender.NonVacuous.Blake2RoundSpan.RowInput
