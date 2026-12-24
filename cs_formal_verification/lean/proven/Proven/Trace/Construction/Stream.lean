module
public import Human.Helpers.Core.ExternalStream

@[expose] public section
namespace Airbender.Trace.Construction.Stream
set_option warningAsError true

/-- A chronological semantic stream schedule. Each selected row consumes its
    current head; strict native clocks identify the same position externally. -/
inductive Path {R : Type} (clock : R → Nat) (read : R → Bool) (response : R → BitVec 32) :
    List R → List (BitVec 32) → Prop where
  | nil (stream) : Path clock read response [] stream
  | cons {row rest stream}
      (head : read row = true → stream.head? = some (response row))
      (later : ∀ r ∈ rest, clock row < clock r)
      (tail : Path clock read response rest (stream.drop (read row).toNat)) :
      Path clock read response (row :: rest) stream

theorem index_first {R : Type} (clock : R → Nat) (read : R → Bool) (row : R) (rest : List R)
    (later : ∀ r ∈ rest, clock row < clock r) : ExternalStream.index clock read (row :: rest) row = 0 := by
  have empty : (rest.filter fun r => read r && decide (clock r < clock row)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r member
    simp [Nat.not_lt_of_ge (Nat.le_of_lt (later r member))]
  simp [ExternalStream.index, empty]

theorem index_tail {R : Type} (clock : R → Nat) (read : R → Bool) (row : R) (rest : List R)
    (later : ∀ r ∈ rest, clock row < clock r) (r : R) (member : r ∈ rest) :
    ExternalStream.index clock read (row :: rest) r = (read row).toNat + ExternalStream.index clock read rest r := by
  cases h : read row <;> simp [ExternalStream.index, later r member, h, Nat.add_comm]

theorem Path.ports {R : Type} {clock : R → Nat} {read : R → Bool} {response : R → BitVec 32}
    {rows stream} (path : Path clock read response rows stream) : ExternalStream.Ports clock read response rows stream := by
  induction path with
  | nil => intro row member; cases member
  | @cons row rest stream head later tail ih =>
    intro r member selected
    rcases List.mem_cons.mp member with same | member
    · subst r
      rw [index_first clock read row rest later]
      cases stream <;> exact head selected
    · rw [index_tail clock read row rest later r member]
      simpa only [List.getElem?_drop, Nat.add_comm] using ih r member selected

end Airbender.Trace.Construction.Stream
