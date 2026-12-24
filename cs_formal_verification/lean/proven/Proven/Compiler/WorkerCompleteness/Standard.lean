module
public import Human.Compiler.WorkerCompleteness
public import Proven.Trace.Construction.UnifiedMixedAdmissibility

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.Proofs
open Arithmetic Trace Trace.Construction ArchitecturalWorker
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem apply_outputs (before : RV.State) (writes : List TimedMemory.Write) :
    applyOutputs before (writes.map fun write => (write.cell,write.value)) = ScheduledWrites.execute before writes := by
  induction writes generalizing before with
  | nil => rfl
  | cons write rest ih =>
    change applyOutputs (CellUpdate.update before write.cell write.value) _ = _
    exact ih _

theorem complete (spec : Spec) : Complete spec := by
  intro cells before after time previous premises
  obtain ⟨abi,cellsAligned,registers,history,aligned,fits,fetched,stepped⟩ := premises
  let image : TimedMemory.Image := fun cell => (previous cell,(cell.readRV before).getD 0)
  have consistent : CellUpdate.Consistent cells before image := CellInitial.consistent cells before cellsAligned
  have beforeTime : TimedMemory.Before image time := history
  have found : RV.decode (RV.read before.rom before.pc 4) = some (.delegate (UnifiedMixedAdmissibility.specification spec).kind) := by
    rw [UnifiedMixedAdmissibility.kind]
    exact fetched
  let cert := (UnifiedMixedAdmissibility.specification spec).invocation cells before after image time
    (UnifiedMixedAdmissibility.admissible spec cells before abi) consistent cellsAligned registers beforeTime aligned fits found stepped
  have kind := WorkerDomain.Spec.invocation_kind (UnifiedMixedAdmissibility.specification spec)
    cells before after image time (UnifiedMixedAdmissibility.admissible spec cells before abi)
    consistent cellsAligned registers beforeTime aligned fits found stepped
  refine ⟨cert.native,?_,cert.row,cert.standard,cert.footprint.locations,?_,?_,?_,?_,?_⟩
  · cases spec <;> rfl
  · cases spec with
    | bigint op carry =>
      change (List.finRange 19).map (Bigint.Construction.MemoryFrame.locations
        (Bigint.Construction.MemoryFrame.config image (UnifiedMixedAdmissibility.operation op) carry)) = _
      have same : Bigint.Construction.MemoryFrame.config image (UnifiedMixedAdmissibility.operation op) carry =
          Bigint.Construction.MemoryFrame.config (CellInitial.initialImage before) (UnifiedMixedAdmissibility.operation op) carry := rfl
      rw [same,UnifiedMixedAdmissibility.bigint_locations]
      rfl
    | blakeG =>
      change (List.finRange 9).map (Blake2G.Construction.MemoryFrame.locations (Blake2G.Construction.MemoryFrame.config image)) = _
      have same : Blake2G.Construction.MemoryFrame.config image =
          Blake2G.Construction.MemoryFrame.config (CellInitial.initialImage before) := rfl
      rw [same,UnifiedMixedAdmissibility.g_locations]
      rfl
    | blakeRound round flags =>
      change (List.finRange 43).map (Blake2Round.Construction.MemoryFrame.locations
        (Blake2Round.Construction.MemoryFrame.config image round flags)) = _
      have same : Blake2Round.Construction.MemoryFrame.config image round flags =
          Blake2Round.Construction.MemoryFrame.config (CellInitial.initialImage before) round flags := rfl
      rw [same,UnifiedMixedAdmissibility.round_locations]
      rfl
  · intro i
    exact cert.footprint.reads i
  · intro i
    exact ⟨cert.bounded i,cert.clock i⟩
  · rw [←UnifiedMixedAdmissibility.kind spec,←kind]
    exact cert.fulfillment
  · have outputs := apply_outputs before (cert.footprint.writes (time+3))
    simp only [WorkerSchedule.ReadFootprint.writes,List.map_map,Function.comp_def,WorkerSchedule.output] at outputs
    rw [outputs]
    exact cert.agreement

end Airbender.Compiler.WorkerCompleteness.Proofs
