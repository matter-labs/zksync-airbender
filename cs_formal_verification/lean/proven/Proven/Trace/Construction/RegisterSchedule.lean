module
public import Proven.Trace.Construction.TimedMemory

@[expose] public section
namespace Airbender.Trace.Construction.RegisterSchedule
open TimedMemory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def refresh (image : TimedMemory.Image) (cell : Cell) (time : Nat) : TimedMemory.Write := ⟨cell, time, (image cell).2⟩

theorem refresh_word (image : TimedMemory.Image) (target cell : Cell) (time : Nat) :
    ((refresh image target time).apply image cell).2 = (image cell).2 := by
  unfold refresh TimedMemory.Write.apply
  split
  · rename_i same
    subst cell
    rfl
  · rfl

def firstWrite (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) : TimedMemory.Write :=
  refresh image (.register (regs 0)) time
def afterFirst (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) : TimedMemory.Image :=
  (firstWrite image time regs).apply image
def secondWrite (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) : TimedMemory.Write :=
  refresh (afterFirst image time regs) (.register (regs 1)) (time + 1)
def afterSecond (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) : TimedMemory.Image :=
  (secondWrite image time regs).apply (afterFirst image time regs)
def lastWrite (time : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32) : TimedMemory.Write :=
  ⟨.register (regs 2), time + 2, value⟩

def writes (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32) : List TimedMemory.Write :=
  [firstWrite image time regs, secondWrite image time regs, lastWrite time regs value]

/-- Predecessors are read after the earlier refreshes, so aliased ports are automatic. -/
def previous (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) : Fin 3 → Nat :=
  ![(image (.register (regs 0))).1,
    (afterFirst image time regs (.register (regs 1))).1,
    (afterSecond image time regs (.register (regs 2))).1]

theorem first_before (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (before : Before image time) :
    Before (afterFirst image time regs) (time + 1) :=
  update_before image time before (firstWrite image time regs) (Nat.le_refl time)

theorem second_before (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (before : Before image time) :
    Before (afterSecond image time regs) (time + 2) := by
  simpa only [secondWrite, refresh, afterSecond, Nat.add_assoc] using update_before (afterFirst image time regs) (time + 1)
    (first_before image time regs before) (secondWrite image time regs) (Nat.le_refl (time + 1))

theorem previous_earlier (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (before : Before image time) :
    ∀ i, previous image time regs i < time + i.val := by
  intro i
  fin_cases i
  · exact before (.register (regs 0))
  · exact first_before image time regs before (.register (regs 1))
  · exact second_before image time regs before (.register (regs 2))

theorem final_before (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32)
    (before : Before image time) : Before (TimedMemory.finish image (writes image time regs value)) (time + 4) := by
  have last := update_before (afterSecond image time regs) (time + 2)
    (second_before image time regs before) (lastWrite time regs value) (Nat.le_refl (time + 2))
  intro cell
  have bound : (TimedMemory.finish image (writes image time regs value) cell).1 < time + 3 := last cell
  omega

theorem second_read (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) :
    (afterFirst image time regs (.register (regs 1))).2 = (image (.register (regs 1))).2 :=
  refresh_word image _ _ time

theorem last_read (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg) :
    (afterSecond image time regs (.register (regs 2))).2 = (image (.register (regs 2))).2 := by
  exact (refresh_word (afterFirst image time regs) _ _ (time + 1)).trans (refresh_word image _ _ time)

end Airbender.Trace.Construction.RegisterSchedule
