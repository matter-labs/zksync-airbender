module
public import Proven.Blake2Round.Construction.MemoryInput
public import Proven.Trace.Construction.WorkerSemantics

@[expose] public section
namespace Airbender.Blake2Round.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable def footprint (image : TimedMemory.Image) (time : Nat) (round : Fin 10) (flags : Fin 8)
    (valid : Valid (input image time round flags))
    (control : Word.ofBitVec (image (.register 12)).2 = ⟨0,flags.val+8*2^round.val⟩)
    (distinct : ((List.finRange 43).map (locations (config image round flags))).Nodup) :
    WorkerSchedule.ReadFootprint ⟨.blakeRound,Construction.assignment (input image time round flags)⟩ image where
  locations := locations (config image round flags)
  distinct := distinct
  nonzero := locations_nonzero (config image round flags)
  reads i := WorkerSchedule.token_of_fields _ image _
    (read_address (input image time round flags) valid i)
    ((read_clock (input image time round flags) i).trans
      (congrArg Clock.encode (input_previous image time round flags i)))
    ((read_word (input image time round flags) valid i).trans (input_values image time round flags control i))

theorem executes (image : TimedMemory.Image) (time : Nat) (round : Fin 10) (flags : Fin 8)
    (cells : List Cell) (before : RV.State)
    (control : Word.ofBitVec (image (.register 12)).2 = ⟨0,flags.val+8*2^round.val⟩)
    (stateAligned : (image (.register 10)).2.toNat%128 = 0)
    (messageAligned : (image (.register 11)).2.toNat%64 = 0)
    (aligned : time%4 = 1) (fits : time+2 < 524288*524288) (previous : TimedMemory.Before image time)
    (distinct : ((List.finRange 43).map (locations (config image round flags))).Nodup)
    (consistent : CellUpdate.Consistent cells before image) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (covered : ∀ i, locations (config image round flags) i ∈ cells) :
    let valid := input_valid image time round flags stateAligned messageAligned aligned fits previous
    let foot := footprint image time round flags valid control distinct
    ∃ next, RV.calls [.blakeRound] (before.setPC before.pc) = some next ∧
      RV.Same next ((ScheduledWrites.execute before (foot.writes (time+2))).setPC (before.pc+4)) := by
  dsimp only
  let valid := input_valid image time round flags stateAligned messageAligned aligned fits previous
  exact WorkerSchedule.blake_round_exec (footprint image time round flags valid control distinct) (holds _ valid)
    consistent cellsAligned covered fits (write_clock _ valid)

end Airbender.Blake2Round.Construction.MemoryFrame
