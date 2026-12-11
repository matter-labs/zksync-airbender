module
public import Proven.Blake2G.Construction.MemoryInput
public import Proven.Trace.Construction.WorkerTokenBinding

@[expose] public section
namespace Airbender.Blake2G.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable def footprint (image : TimedMemory.Image) (time : Nat)
    (valid : Valid (input image time))
    (distinct : ((List.finRange 9).map (locations (config image))).Nodup) :
    WorkerSchedule.ReadFootprint ⟨.blakeG,Construction.assignment (input image time)⟩ image where
  locations := locations (config image)
  distinct := distinct
  nonzero := locations_nonzero (config image)
  reads i := WorkerSchedule.token_of_fields _ image _
    (read_address (input image time) valid i) (read_clock (input image time) i)
    ((read_word (input image time) valid i).trans (input_values image time valid.operands.control i))

/-- Architectural register/RAM operands construct the actual native G port
    schedule and its guest execution; no source or acceptance premise is assumed. -/
theorem executes (image : TimedMemory.Image) (time : Nat) (cells : List Cell) (before : RV.State)
    (control : (image (.register 12)).2.toNat < 256)
    (stateAligned : (image (.register 10)).2.toNat%64 = 0)
    (messageAligned : (image (.register 11)).2.toNat%64 = 0)
    (aligned : time%4 = 1) (fits : time+2 < 524288*524288) (previous : TimedMemory.Before image time)
    (distinct : ((List.finRange 9).map (locations (config image))).Nodup)
    (consistent : CellUpdate.Consistent cells before image) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, locations (config image) i ∈ cells) :
    let valid := input_valid image time control stateAligned messageAligned aligned fits previous
    let foot := footprint image time valid distinct
    ∃ next, RV.calls [.blakeG] (before.setPC before.pc) = some next ∧
      RV.Same next ((ScheduledWrites.execute before (foot.writes (time+2))).setPC (before.pc+4)) := by
  dsimp only
  let valid := input_valid image time control stateAligned messageAligned aligned fits previous
  exact WorkerSchedule.blake_g_exec (footprint image time valid distinct) (holds _ valid) rfl
    consistent cellsAligned covered fits (write_clock _ valid)

end Airbender.Blake2G.Construction.MemoryFrame
