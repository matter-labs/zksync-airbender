module
public import Proven.Bigint.Construction.MemoryInput
public import Proven.Trace.Construction.WorkerSemantics

@[expose] public section
namespace Airbender.Bigint.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable def footprint (image : TimedMemory.Image) (time : Nat) (operation : Operation) (carry : Bool)
    (valid : Valid (input image time operation carry))
    (control : Word.ofBitVec (image (.register 12)).2 = ⟨control operation carry,0⟩)
    (distinct : ((List.finRange 19).map (locations (config image operation carry))).Nodup) :
    WorkerSchedule.ReadFootprint ⟨.bigint,assignment (input image time operation carry)⟩ image where
  locations := locations (config image operation carry)
  distinct := distinct
  nonzero := locations_nonzero (config image operation carry)
  reads i := WorkerSchedule.token_of_fields _ image _
    (read_address (input image time operation carry) valid i) (read_clock (input image time operation carry) i)
    ((read_word (input image time operation carry) i).trans (input_values image time operation carry control i))

theorem executes (image : TimedMemory.Image) (time : Nat) (operation : Operation) (carry : Bool)
    (cells : List Cell) (before : RV.State)
    (control : Word.ofBitVec (image (.register 12)).2 = ⟨control operation carry,0⟩)
    (destinationAligned : (image (.register 10)).2.toNat%32 = 0)
    (sourceAligned : (image (.register 11)).2.toNat%32 = 0)
    (aligned : time%4 = 1) (fits : time+2 < 524288*524288) (previous : TimedMemory.Before image time)
    (distinct : ((List.finRange 19).map (locations (config image operation carry))).Nodup)
    (consistent : CellUpdate.Consistent cells before image) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, locations (config image operation carry) i ∈ cells) :
    let valid := input_valid image time operation carry destinationAligned sourceAligned aligned fits previous
    let foot := footprint image time operation carry valid control distinct
    ∃ next, RV.exec before (.delegate .bigint) = some next ∧
      RV.Same next ((ScheduledWrites.execute before (foot.writes (time+2))).setPC (before.pc+4)) := by
  dsimp only
  let valid := input_valid image time operation carry destinationAligned sourceAligned aligned fits previous
  exact WorkerSchedule.bigint_exec (footprint image time operation carry valid control distinct) (source_holds _ valid)
    consistent cellsAligned covered fits (write_clock _ valid)

end Airbender.Bigint.Construction.MemoryFrame
