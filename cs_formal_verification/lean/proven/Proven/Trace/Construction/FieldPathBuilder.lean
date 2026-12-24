module
public import Proven.Trace.Construction.FieldInstructions
public import Proven.Trace.Construction.FieldPath
public import Proven.Trace.Construction.Execution

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct the complete native row path by following the actual execution.
    Only fetched instruction support, clock capacity and the architectural
    cell-image invariant enter; row acceptance is produced by constructors. -/
theorem build_path_with_pcs (profile : Standard.Profile) (cells : List Cell) (cellsAligned : ∀ c ∈ cells, c.Aligned)
    (registers : ∀ r, Cell.register r ∈ cells) (states : List RV.State) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (steps : ∀ edge ∈ links before states, RV.stepAt (profile.romLimbs * 65536) edge.1 = some edge.2)
    (supported : ∀ edge ∈ links before states, CellRow.Supported cells edge.1)
    (consistent : CellUpdate.Consistent cells before image)
    (history : TimedMemory.Before image time) (aligned : time % 4 = 0)
    (fits : time + 4 * states.length < 524288 * 524288) :
    ∃ rows last finalTime, Path profile cells before image time rows (endpoint before states) last finalTime ∧
      rows.length = states.length ∧
      CellUpdate.Consistent cells (endpoint before states) last ∧
      rows.map (fun row => row.start.word.toBitVec) = (links before states).map (fun edge => edge.1.pc) := by
  induction states generalizing before image time with
  | nil => exact ⟨[], image, time, .nil before image time, rfl, consistent, rfl⟩
  | cons next rest ih =>
    have stepped := steps (before, next) List.mem_cons_self
    have fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ profile.romLimbs * 65536 := by
      unfold RV.stepAt at stepped
      split at stepped
      · assumption
      · cases stepped
    obtain ⟨spec, fetched, covered⟩ := supported (before, next) List.mem_cons_self
    have pcFits : before.pc.toNat + 4 < 4294967296 := by
      have capacity : profile.romLimbs * 65536 < 4294967296 := by cases profile <;> decide
      omega
    have firstFits : time + 4 < 524288 * 524288 := by simp only [List.length_cons] at fits; omega
    let cert := instruction spec profile cells before next image time consistent registers covered cellsAligned history pcFits aligned firstFits fetched stepped
    have result := cert.consistent_next consistent cellsAligned
    have laterHistory := CellSchedule.final_before image time ![.register cert.first,cert.second,cert.third] cert.value history
    obtain ⟨rows, last, finalTime, path, length, final, pcs⟩ := ih next cert.nextImage (time + 4)
      (fun edge member => steps edge (List.mem_cons_of_mem _ member))
      (fun edge member => supported edge (List.mem_cons_of_mem _ member)) result laterHistory
      (by omega) (by simp only [List.length_cons] at fits; omega)
    refine ⟨cert.row :: rows, last, finalTime,
      .cons cert stepped aligned path, by simp only [List.length_cons, length], final, ?_⟩
    have start : cert.row.start = PCState.boundary before.pc (Clock.encode time) := cert.start
    simp only [List.map_cons,links,pcs,start,boundary_word]

theorem build_path (profile : Standard.Profile) (cells : List Cell) (cellsAligned : ∀ c ∈ cells, c.Aligned)
    (registers : ∀ r, Cell.register r ∈ cells) (states : List RV.State) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (steps : ∀ edge ∈ links before states, RV.stepAt (profile.romLimbs * 65536) edge.1 = some edge.2)
    (supported : ∀ edge ∈ links before states, CellRow.Supported cells edge.1)
    (consistent : CellUpdate.Consistent cells before image)
    (history : TimedMemory.Before image time) (aligned : time % 4 = 0)
    (fits : time + 4 * states.length < 524288 * 524288) :
    ∃ rows last finalTime, Path profile cells before image time rows (endpoint before states) last finalTime ∧
      rows.length = states.length ∧
      CellUpdate.Consistent cells (endpoint before states) last := by
  obtain ⟨rows,last,finalTime,path,length,final,pcs⟩ :=
    build_path_with_pcs profile cells cellsAligned registers states before image time steps supported
      consistent history aligned fits
  exact ⟨rows,last,finalTime,path,length,final⟩

end Airbender.Trace.Construction.FieldRow
