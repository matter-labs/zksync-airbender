module
public import Human.Helpers.Memory.InitialImageRV
public import Proven.Arithmetic.Word

@[expose] public section
namespace Airbender.Trace.Construction
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- An architectural cell value and its latest native access time. -/
abbrev Contents (p : Nat) := (ZMod p × ZMod p) × BitVec 32
abbrev Image (p : Nat) := Cell → Contents p

structure Write (p : Nat) where
  cell : Cell
  contents : Contents p

def token (image : Image p) (cell : Cell) : MemoryToken p :=
  let word := Word.ofBitVec (image cell).2
  ⟨cell.addressCode, (image cell).1, Nat.pair word.lo word.hi⟩

def Write.apply (write : Write p) (image : Image p) : Image p :=
  fun cell => if cell = write.cell then write.contents else image cell

def Write.edge (write : Write p) (image : Image p) : MemoryToken p × MemoryToken p :=
  (token image write.cell, token (write.apply image) write.cell)

def finish (image : Image p) : List (Write p) → Image p
  | [] => image
  | write :: rest => finish (write.apply image) rest

def edges (image : Image p) : List (Write p) → List (MemoryToken p × MemoryToken p)
  | [] => []
  | write :: rest => write.edge image :: edges (write.apply image) rest

private theorem unchanged (write : Write p) (image : Image p) (cell : Cell)
    (other : cell ≠ write.cell) : token (write.apply image) cell = token image cell := by
  simp [token, Write.apply, other]

/-- Updating one tracked cell consumes its old token and produces its new token. -/
theorem exchange (cells : List Cell) (distinct : cells.Nodup) (write : Write p)
    (present : write.cell ∈ cells) (image : Image p) :
    (cells.map (token image) ++ [(write.edge image).2]).Perm
      (cells.map (token (write.apply image)) ++ [(write.edge image).1]) := by
  induction cells with
  | nil => cases present
  | cons cell rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp present with same | present
    · subst cell
      have tail : rest.map (token (write.apply image)) = rest.map (token image) := by
        apply List.map_congr_left
        intro cell member
        exact unchanged write image cell (by intro eq; exact absent (eq ▸ member))
      simp only [List.map_cons, tail, List.cons_append, Write.edge]
      let old := token image write.cell
      let new := token (write.apply image) write.cell
      let tail := rest.map (token image)
      exact ((@List.perm_append_comm (MemoryToken p) tail [new]).cons old).trans
        ((List.Perm.swap new old tail).trans
          ((@List.perm_append_comm (MemoryToken p) [old] tail).cons new))
    · have other : cell ≠ write.cell := by
        intro same
        exact absent (same ▸ present)
      simp only [List.map_cons, List.cons_append, unchanged write image cell other]
      exact (ih unique present).cons _

/-- The complete native read/write permutation is constructed by executing the updates.
    No token matching or circuit acceptance is a premise. -/
theorem memory_permutation (cells : List Cell) (distinct : cells.Nodup)
    (writes : List (Write p)) (inside : ∀ write ∈ writes, write.cell ∈ cells) (image : Image p) :
    (cells.map (token image) ++ (edges image writes).map Prod.snd).Perm
      (cells.map (token (finish image writes)) ++ (edges image writes).map Prod.fst) := by
  induction writes generalizing image with
  | nil => exact List.Perm.refl _
  | cons write rest ih =>
    have one := exchange cells distinct write (inside write List.mem_cons_self) image
    have later := ih (fun w hw => inside w (List.mem_cons_of_mem _ hw)) (write.apply image)
    rw [List.perm_iff_count] at one later ⊢
    intro value
    have first := one value
    have remaining := later value
    simp only [edges, finish, List.map_cons, List.count_append, List.count_cons] at first remaining ⊢
    omega

/-- An initial image uses the architectural word and a zero predecessor clock. -/
def initial (values : Cell → BitVec 32) : Image p := fun cell => ((0, 0), values cell)

theorem initial_token (values : Cell → BitVec 32) (cell : Cell) :
    token (initial (p := p) values) cell = cell.initialToken (values cell) := rfl

end Airbender.Trace.Construction
