module
public import Proven.NonVacuous.Blake2RoundSpan.MessageValues
public import Proven.Blake2Round.Schedule

@[expose] public section

/-! The 32 message-schedule equations of an honest round row (imported constraints 74 to 105) hold: each sums, over
    the ten round bits, the round's selected message limb (`Schedule.Proofs.round_sum`); the honest mode products
    select the compression and side modes, and the round mask selects the row's round, whose scheduled word is the honest column. -/

namespace Airbender.NonVacuous.Blake2RoundSpan
open Blake2Round.Schedule.Proofs
open scoped BigOperators

variable {p : Nat} [Fact p.Prime]

theorem schedule_asserts (x : RowInput) (setup : Table (ZMod p) (fields 6)) (j : Nat) (hj : j < 16) (limb : Nat)
    (hl : limb < 2) :
    ((FlatOperation.constraints (Blake2Round.importedConstraints setup)).get
      ⟨74 + 2 * j + limb, by rw [Blake2Round.constraint_count]; omega⟩).eval
        (Verification.environment x.assignment) = 0 := by
  have products := fun r hr => assignment_products (p := p) x (r := r) hr
  have shape := message_shape setup ⟨j, hj⟩ ⟨limb, hl⟩
  simp only at shape
  rw [shape, messageConstraint, Expression.eval, Expression.eval, round_sum products ⟨j, hj⟩ limb 10 le_rfl]
  have bit (r : Fin 10) : x.assignment (p := p) (142 + r.val) = if r = x.round then 1 else 0 := by
    rw [assignment_round_bit x r.isLt]
    simp only [Fin.ext_iff]
  simp only [bit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Expression.eval, Verification.environment]
  rw [assignment_selected_message x (column x.round ⟨j, hj⟩).isLt hl, RowInput.assignment, RowInput.column_scheduled x (by omega) (by omega),
    show (224 + 2 * j + limb - 224) / 2 = j by omega, show (224 + 2 * j + limb - 224) % 2 = limb by omega]
  simp only [RowInput.sched]
  have index : (Fin.ofNat 16 j : Fin 16) = ⟨j, hj⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hj])
  simp only [index, Fin.getElem_fin]
  push_cast
  ring

end Airbender.NonVacuous.Blake2RoundSpan
