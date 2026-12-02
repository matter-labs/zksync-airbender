module
public import Proven.Trace.Construction.UnifiedMixedArguments
public import Proven.Compiler.MemoryCompositionNative
public import Proven.UnifiedReduced.Standard.Execution
public import Human.Trace.UnifiedReduced.BabyBearNativeTrace

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedMixedBoundary
open Arithmetic Compiler PaddingBoundary UnifiedReduced UnifiedBoundary
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- A fixed commitment plus extension maps supplies the existing native soundness premises. -/
theorem inputs_of_commitment {trace initial cells} (main : BabyBear.NativeSoundnessCommitment trace initial cells)
    {E : Type} [CommRing E] {challenges : NativeMemory.Challenges E} (extended : main.toNativeTraceCommitment.Extends challenges) :
    BabyBear.NativeTraceInputs challenges trace initial cells := by
  obtain ⟨values,workerValues,cpu,worker⟩ := extended
  exact .mk main.boot main.instructions main.stream main.setup {
    workerRows := ⟨main.workerCertificates,workerValues,worker,main.workerSelectors,main.standardRows,main.splitRows⟩
    rows := main.rows, extensions := cpu, «selectors» := main.selectors, production := main.production }

/-- Construct all main witnesses before quantifying over the extension challenges. -/
theorem commitment_of_path
    {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)} {workers : List WorkerCertificate} (reset : Reset initial)
    (path : UnifiedCycle.Path cells initial (CellInitial.initialImage initial) 4 rows workers after last finalTime)
    (fits : finalTime < 524288*524288) (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (setup : NativePublicSetup.Bound initial program (NativePublicSetup.rows initial program))
    (covered : ∀ row ∈ rows, row.start.word.toBitVec ∈ addresses) :
    ∃ main : BabyBear.NativeTraceCommitment (trace initial after last finalTime rows) initial cells,
      main.program = program ∧ ∀ (E : Type) [CommRing E] (challenges : NativeMemory.Challenges E), main.Extends challenges := by
  let tables := NativePublicSetup.rows initial program
  let native := trace initial after last finalTime rows
  obtain ⟨certified,same⟩ := path.native_rows initial addresses program rfl publicImage covered
  let erased := certified.map (fun cert => cert.toUnifiedRowCertificate)
  have publicBoot := boot_of_states (last := last) reset path.states fits addresses program publicImage
  have production := NativeMemory.unified_native_production publicBoot setup (arguments reset path certified same)
  have activeTrace : active native = native := active_trace path initial
  have activeWorkers : Machine.activeWorkers (workerPools workers) = workerPools workers := active_workers workers
  have masked : NativeMemory.PaddedRamPermutation native (workerPools workers) := by
    apply (NativeMemory.padded_active native (workerPools workers)).mpr
    rw [activeTrace,activeWorkers]
    exact production
  have binding : native.rows = erased.map (fun cert => cert.row) := by
    change rows = (certified.map (fun cert => cert.toUnifiedRowCertificate)).map (fun cert => cert.row)
    simpa only [List.map_map,Function.comp_def] using same.symm
  have activeBoot : Machine.BootInputs .unified (active native) initial cells program InitsTeardowns.unifiedLayout
      (instances (TimedMemory.nativeImage last)) := by
    rw [activeTrace]
    exact publicBoot
  have stream : Machine.UnifiedStreamPorts (active native) initial.input := by
    rw [activeTrace]
    exact path.stream fits
  obtain ⟨workerCertificates,flags,standard,split⟩ := padded_worker_rows path
  let main : BabyBear.NativeTraceCommitment native initial cells := {
    workers := workerPools workers, program := program, inits := instances (TimedMemory.nativeImage last),
    tables := tables, certificates := erased, workerCertificates := workerCertificates,
    boot := activeBoot, stream := stream, setup := setup, rows := binding,
    «selectors» := by
      intro cert member
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp member
      exact Or.inr original.active
    workerSelectors := flags, standardRows := standard, splitRows := split, production := masked }
  refine ⟨main,rfl,?_⟩
  intro E _ challenges
  exact ⟨erased.map (unifiedCanonical challenges),workerCertificates.map (workerProgramValues challenges),
    unified_extensions challenges erased,forall₂_map workerCertificates _ (workerProgramValues_holds challenges)⟩

/-- Preserve every original soundness premise using the visited program, separately
    from the physical commitment against the entire public decoder image. -/
theorem soundness_commitment_of_path
    {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)} {workers : List WorkerCertificate} (reset : Reset initial)
    (path : UnifiedCycle.Path cells initial (CellInitial.initialImage initial) 4 rows workers after last finalTime)
    (fits : finalTime < 524288*524288) :
    ∃ main : BabyBear.NativeSoundnessCommitment (trace initial after last finalTime rows) initial cells,
      ∀ (E : Type) [CommRing E] (challenges : NativeMemory.Challenges E), main.toNativeTraceCommitment.Extends challenges := by
  let visited := rows.map fun row => row.start.word.toBitVec
  obtain ⟨main,binding,extended⟩ := commitment_of_path reset path fits (ProgramImage.addresses visited)
    (ProgramImage.program initial visited) (ProgramImage.image initial visited) (UnifiedPublicSetup.bound initial visited)
    path.addresses_cover
  refine ⟨⟨main,?_⟩,extended⟩
  rw [binding]
  exact path.program_noSpecial5 initial rfl

/-- Soundness witnesses keep the original native input interface. -/
theorem native_inputs_of_path {E : Type} [CommRing E] (challenges : NativeMemory.Challenges E)
    {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)} {workers : List WorkerCertificate} (reset : Reset initial)
    (path : UnifiedCycle.Path cells initial (CellInitial.initialImage initial) 4 rows workers after last finalTime)
    (fits : finalTime < 524288*524288) :
    BabyBear.NativeTraceInputs challenges (trace initial after last finalTime rows) initial cells := by
  obtain ⟨main,extended⟩ := soundness_commitment_of_path reset path fits
  exact inputs_of_commitment main (extended E challenges)


theorem native_of_path {E : Type} [CommRing E] (challenges : NativeMemory.Challenges E)
    {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)} {workers : List WorkerCertificate} (reset : Reset initial)
    (path : UnifiedCycle.Path cells initial (CellInitial.initialImage initial) 4 rows workers after last finalTime)
    (fits : finalTime < 524288*524288) :
    Standard.NativeEvidence .babyBear (trace initial after last finalTime rows) initial cells := by
  cases native_inputs_of_path challenges reset path fits with
  | mk boot instructions stream setup arguments =>
    exact Standard.NativeEvidence.babyBear boot instructions stream setup arguments

end Airbender.Trace.Construction.UnifiedMixedBoundary
