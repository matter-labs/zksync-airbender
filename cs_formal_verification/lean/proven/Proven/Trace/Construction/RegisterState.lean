module
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.Trace.Construction.RegisterState
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Refreshes preserve every word, then the destination update changes exactly
    one register cell, including when it aliases either read port. -/
theorem final_word (image : TimedMemory.Image) (time : Nat) (regs : Fin 3 → RV.Reg)
    (value : BitVec 32) (cell : Cell) :
    (TimedMemory.finish image (RegisterSchedule.writes image time regs value) cell).2 =
      if cell = .register (regs 2) then value else (image cell).2 := by
  change ((RegisterSchedule.lastWrite time regs value).apply
    (RegisterSchedule.afterSecond image time regs) cell).2 = _
  unfold TimedMemory.Write.apply RegisterSchedule.lastWrite
  split
  · rfl
  · exact (RegisterSchedule.refresh_word (RegisterSchedule.afterFirst image time regs) _ _ (time + 1)).trans
      (RegisterSchedule.refresh_word image _ _ time)

/-- The executed native memory schedule preserves the architectural register
    image after the matching destination update. -/
theorem consistent (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (regs : Fin 3 → RV.Reg) (value : BitVec 32)
    (initial : ∀ r, (image (.register r)).2 = before.getReg r)
    (zero : regs 2 = 0 → value = 0) :
    ∀ r, (TimedMemory.finish image (RegisterSchedule.writes image time regs value) (.register r)).2 =
      (Registers.update before (regs 2) value).getReg r := by
  intro r
  rw [final_word, Registers.update_getReg before (regs 2) value zero]
  simp only [Cell.register.injEq, initial]

/-- Local row soundness transfers that invariant to the actual next RV state. -/
theorem consistent_next (before after : RV.State) (image : TimedMemory.Image) (time : Nat)
    (regs : Fin 3 → RV.Reg) (value pc : BitVec 32)
    (initial : ∀ r, (image (.register r)).2 = before.getReg r)
    (zero : regs 2 = 0 → value = 0)
    (same : RV.Same after {Registers.update before (regs 2) value with pc := pc}) :
    ∀ r, (TimedMemory.finish image (RegisterSchedule.writes image time regs value) (.register r)).2 =
      after.getReg r := by
  intro r
  exact (consistent before image time regs value initial zero r).trans (same.2.1 r).symm

end Airbender.Trace.Construction.RegisterState
