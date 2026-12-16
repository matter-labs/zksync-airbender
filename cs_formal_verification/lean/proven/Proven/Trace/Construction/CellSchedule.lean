module
public import Proven.Trace.Construction.RegisterSchedule

@[expose] public section
namespace Airbender.Trace.Construction.CellSchedule
open TimedMemory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

abbrev refresh := RegisterSchedule.refresh
abbrev refresh_word := RegisterSchedule.refresh_word

def firstWrite (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) : TimedMemory.Write :=
  refresh image (ports 0) time
def afterFirst (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) : TimedMemory.Image :=
  (firstWrite image time ports).apply image
def secondWrite (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) : TimedMemory.Write :=
  refresh (afterFirst image time ports) (ports 1) (time + 1)
def afterSecond (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) : TimedMemory.Image :=
  (secondWrite image time ports).apply (afterFirst image time ports)
def lastWrite (time : Nat) (ports : Fin 3 → Cell) (value : BitVec 32) : TimedMemory.Write :=
  ⟨ports 2, time + 2, value⟩

def writes (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) (value : BitVec 32) : List TimedMemory.Write :=
  [firstWrite image time ports, secondWrite image time ports, lastWrite time ports value]

/-- Predecessors are read after the earlier refreshes, so aliased ports are automatic. -/
def previous (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) : Fin 3 → Nat :=
  ![(image (ports 0)).1,
    (afterFirst image time ports (ports 1)).1,
    (afterSecond image time ports (ports 2)).1]

theorem first_before (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) (before : Before image time) :
    Before (afterFirst image time ports) (time + 1) :=
  update_before image time before (firstWrite image time ports) (Nat.le_refl time)

theorem second_before (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) (before : Before image time) :
    Before (afterSecond image time ports) (time + 2) := by
  simpa only [secondWrite, refresh, RegisterSchedule.refresh, afterSecond, Nat.add_assoc] using update_before (afterFirst image time ports) (time + 1)
    (first_before image time ports before) (secondWrite image time ports) (Nat.le_refl (time + 1))

theorem previous_earlier (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) (before : Before image time) :
    ∀ i, previous image time ports i < time + i.val := by
  intro i
  fin_cases i
  · exact before (ports 0)
  · exact first_before image time ports before (ports 1)
  · exact second_before image time ports before (ports 2)

theorem final_before (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) (value : BitVec 32)
    (before : Before image time) : Before (TimedMemory.finish image (writes image time ports value)) (time + 4) := by
  have last := update_before (afterSecond image time ports) (time + 2)
    (second_before image time ports before) (lastWrite time ports value) (Nat.le_refl (time + 2))
  intro cell
  have bound : (TimedMemory.finish image (writes image time ports value) cell).1 < time + 3 := last cell
  omega

theorem second_read (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) :
    (afterFirst image time ports (ports 1)).2 = (image (ports 1)).2 :=
  refresh_word image _ _ time

theorem last_read (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell) :
    (afterSecond image time ports (ports 2)).2 = (image (ports 2)).2 := by
  exact (refresh_word (afterFirst image time ports) _ _ (time + 1)).trans (refresh_word image _ _ time)

end Airbender.Trace.Construction.CellSchedule
