module
public import Proven.Trace.Construction.UnifiedArguments
public import Proven.Compiler.MemoryCompositionNative
public import Proven.UnifiedReduced.Standard.Execution

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedBoundary
open Arithmetic Compiler PaddingBoundary UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Construct the complete native execution premises uniformly under arbitrary
    shared extension challenges, including the single production RAM permutation. -/
theorem native_of_path {E : Type} [CommRing E] (challenges : NativeMemory.Challenges E)
    {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)} (reset : Reset initial)
    (path : FieldRow.Path .babyBear cells initial (CellInitial.initialImage initial) 4 rows after last finalTime)
    (fits : finalTime < 524288*524288) :
    Standard.NativeEvidence .babyBear (trace initial after last finalTime rows) initial cells := by
  let visited := rows.map fun row => row.start.word.toBitVec
  let addresses := ProgramImage.addresses visited
  let program := ProgramImage.program initial visited
  let tables := NativePublicSetup.rows initial program
  let native := trace initial after last finalTime rows
  have publicImage : rvMachineProgramImage .unified initial addresses = some program := ProgramImage.image initial visited
  obtain ⟨certified,same⟩ := path.native_rows initial addresses program rfl publicImage path.addresses_cover
  let erased := certified.map (fun cert => cert.toUnifiedRowCertificate)
  have publicBoot := boot reset path fits addresses program publicImage
  have setup := UnifiedPublicSetup.bound initial visited
  have production := NativeMemory.unified_native_production publicBoot setup (arguments reset path certified same)
  have activeTrace : active native = native := active_trace path
  have activeWorkers : Machine.activeWorkers workers = workers := rfl
  have masked : NativeMemory.PaddedRamPermutation native workers := by
    apply (NativeMemory.padded_active native workers).mpr
    rw [activeTrace,activeWorkers]
    exact production
  have binding : native.rows = erased.map (fun cert => cert.row) := by
    change rows = (certified.map (fun cert => cert.toUnifiedRowCertificate)).map (fun cert => cert.row)
    simpa only [List.map_map,Function.comp_def] using same.symm
  have padded : PaddedUnifiedPermutationArguments challenges tables erased
      (erased.map (unifiedCanonical challenges)) native workers := {
    workerRows := padded_rows_extended challenges padded_worker_rows
    rows := binding
    extensions := unified_extensions challenges erased
    «selectors» := by
      intro cert member
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp member
      exact Or.inr original.active
    production := masked }
  have activeBoot : Machine.BootInputs .unified (active native) initial cells program InitsTeardowns.unifiedLayout
      (instances (TimedMemory.nativeImage last)) := by
    rw [activeTrace]
    exact publicBoot
  have stream : Machine.UnifiedStreamPorts (active native) initial.input := by
    rw [activeTrace]
    exact path.stream fits
  exact Standard.NativeEvidence.babyBear activeBoot (path.program_noSpecial5 initial rfl) stream setup padded

end Airbender.Trace.Construction.UnifiedBoundary
