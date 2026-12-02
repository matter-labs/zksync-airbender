module
public import Proven.Trace.Construction.CellUpdate
public import Proven.Trace.Construction.CellSchedule

@[expose] public section
namespace Airbender.Trace.Construction.CellState
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem final_word (image : TimedMemory.Image) (time : Nat) (ports : Fin 3 → Cell)
    (value : BitVec 32) (cell : Cell) :
    (TimedMemory.finish image (CellSchedule.writes image time ports value) cell).2 =
      if cell = ports 2 then value else (image cell).2 := by
  change ((CellSchedule.lastWrite time ports value).apply (CellSchedule.afterSecond image time ports) cell).2 = _
  unfold TimedMemory.Write.apply CellSchedule.lastWrite
  split
  · rfl
  · exact (CellSchedule.refresh_word (CellSchedule.afterFirst image time ports) _ _ (time + 1)).trans
      (CellSchedule.refresh_word image _ _ time)

theorem consistent (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (time : Nat) (ports : Fin 3 → Cell) (value : BitVec 32)
    (initial : CellUpdate.Consistent cells before image) (inside : ∀ i, ports i ∈ cells)
    (aligned : ∀ c ∈ cells, c.Aligned) (zero : ports 2 = .register 0 → value = 0) :
    CellUpdate.Consistent cells (CellUpdate.update before (ports 2) value)
      (TimedMemory.finish image (CellSchedule.writes image time ports value)) := by
  intro cell member
  rw [final_word]
  exact CellUpdate.consistent_update cells before image (ports 2) value initial (inside 2) aligned zero cell member

theorem consistent_next (cells : List Cell) (before after : RV.State) (image : TimedMemory.Image)
    (time : Nat) (ports : Fin 3 → Cell) (value pc : BitVec 32) (stream : List (BitVec 32))
    (initial : CellUpdate.Consistent cells before image) (inside : ∀ i, ports i ∈ cells)
    (aligned : ∀ c ∈ cells, c.Aligned) (zero : ports 2 = .register 0 → value = 0)
    (same : RV.Same after {CellUpdate.update before (ports 2) value with pc := pc, input := stream}) :
    CellUpdate.Consistent cells after (TimedMemory.finish image (CellSchedule.writes image time ports value)) := by
  intro cell member
  rw [Proofs.readRV_congr_same same, CellUpdate.read_controls]
  exact consistent cells before image time ports value initial inside aligned zero cell member

end Airbender.Trace.Construction.CellState
