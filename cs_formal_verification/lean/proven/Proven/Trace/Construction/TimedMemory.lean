module
public import Proven.Trace.Construction.Memory
public import Proven.Trace.Construction.Clock

@[expose] public section
namespace Airbender.Trace.Construction.TimedMemory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

abbrev Image := Cell → Nat × BitVec 32

structure Write where
  cell : Cell
  time : Nat
  value : BitVec 32

def Write.apply (write : Write) (image : Image) : Image :=
  fun cell => if cell = write.cell then (write.time, write.value) else image cell

def finish (image : Image) : List Write → Image
  | [] => image
  | write :: rest => finish (write.apply image) rest

def times (image : Image) : List Write → List (Nat × Nat)
  | [] => []
  | write :: rest => ((image write.cell).1, write.time) :: times (write.apply image) rest

def Before (image : Image) (boundary : Nat) : Prop := ∀ cell, (image cell).1 < boundary

theorem update_before (image : Image) (boundary : Nat) (before : Before image boundary)
    (write : Write) (later : boundary ≤ write.time) : Before (write.apply image) (write.time + 1) := by
  intro cell
  unfold Write.apply
  split
  · simp
  · have old := before cell
    omega

/-- An increasing architectural schedule constructs strict predecessor timestamps.
    The previous clocks are read from the updated image, including repeated cells. -/
theorem previous_strict (image : Image) (boundary : Nat) (before : Before image boundary)
    (writes : List Write) (ordered : writes.Pairwise (fun a b => a.time < b.time))
    (later : ∀ write ∈ writes, boundary ≤ write.time) :
    ∀ pair ∈ times image writes, pair.1 < pair.2 := by
  induction writes generalizing image boundary with
  | nil => intro pair member; cases member
  | cons write rest ih =>
    obtain ⟨next, ordered⟩ := List.pairwise_cons.mp ordered
    intro pair member
    rcases List.mem_cons.mp member with same | member
    · subst pair
      exact lt_of_lt_of_le (before write.cell) (later write List.mem_cons_self)
    · exact ih (write.apply image) (write.time + 1)
        (update_before image boundary before write (later write List.mem_cons_self)) ordered
        (fun other present => by have newer := next other present; omega) pair member

/-- Different cells may share a timestamp. Only repeated accesses to the same cell
    must be strictly ordered, as required by native worker footprints. -/
theorem previous_strict_per_cell (image : Image) (writes : List Write)
    (ordered : writes.Pairwise (fun a b => a.cell = b.cell → a.time < b.time))
    (initial : ∀ write ∈ writes, (image write.cell).1 < write.time) :
    ∀ pair ∈ times image writes, pair.1 < pair.2 := by
  induction writes generalizing image with
  | nil => intro pair member; cases member
  | cons write rest ih =>
    obtain ⟨next, ordered⟩ := List.pairwise_cons.mp ordered
    intro pair member
    rcases List.mem_cons.mp member with same | member
    · subst pair
      exact initial write List.mem_cons_self
    · apply ih (write.apply image) ordered _ pair member
      intro other present
      by_cases same : other.cell = write.cell
      · simpa only [Write.apply, same, ↓reduceIte] using next other present same.symm
      · simpa only [Write.apply, same, ↓reduceIte] using
          initial other (List.mem_cons_of_mem _ present)

def nativeImage {p : Nat} (image : Image) : Construction.Image p :=
  fun cell => (Clock.encode (image cell).1, (image cell).2)

def Write.native {p : Nat} (write : Write) : Construction.Write p :=
  ⟨write.cell, Clock.encode write.time, write.value⟩

theorem native_update {p : Nat} (write : Write) (image : Image) :
    nativeImage (p := p) (write.apply image) = write.native.apply (nativeImage image) := by
  funext cell
  by_cases same : cell = write.cell <;>
    simp [nativeImage, Write.apply, Construction.Write.apply, Write.native, same]

theorem native_finish {p : Nat} (image : Image) (writes : List Write) :
    Construction.finish (nativeImage (p := p) image) (writes.map Write.native) =
      nativeImage (finish image writes) := by
  induction writes generalizing image with
  | nil => rfl
  | cons write rest ih =>
    simpa only [List.map_cons, Construction.finish, finish, ← native_update] using ih (write.apply image)

/-- Encoding the executed architectural updates constructs the exact field-token permutation. -/
theorem native_permutation {p : Nat} (cells : List Cell) (distinct : cells.Nodup)
    (image : Image) (writes : List Write) (inside : ∀ write ∈ writes, write.cell ∈ cells) :
    (cells.map (Construction.token (nativeImage (p := p) image)) ++
      (Construction.edges (nativeImage image) (writes.map Write.native)).map Prod.snd).Perm
    (cells.map (Construction.token (nativeImage (finish image writes))) ++
      (Construction.edges (nativeImage image) (writes.map Write.native)).map Prod.fst) := by
  have result := Construction.memory_permutation cells distinct (writes.map (Write.native (p := p)))
    (fun write member => by
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact inside original present) (nativeImage image)
  rw [native_finish] at result
  exact result

end Airbender.Trace.Construction.TimedMemory
