module
public import Proven.Trace.Construction.CellInstructions
public import Proven.Trace.Construction.CellPath
public import Proven.Trace.Construction.Execution

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct the complete native row path by following the actual execution.
    Only fetched instruction support, clock capacity and the architectural
    cell-image invariant enter; row acceptance is produced by constructors. -/
theorem build_path (cells : List Cell) (cellsAligned : ∀ c ∈ cells, c.Aligned)
    (registers : ∀ r, Cell.register r ∈ cells) (states : List RV.State) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (steps : ∀ edge ∈ links before states, Proth120.step edge.1 = some edge.2)
    (supported : ∀ edge ∈ links before states, Supported cells edge.1)
    (consistent : CellUpdate.Consistent cells before image)
    (history : TimedMemory.Before image time) (aligned : time % 4 = 0)
    (fits : time + 4 * states.length < 524288 * 524288) :
    ∃ rows last finalTime, Path cells before image time rows (endpoint before states) last finalTime ∧
      rows.length = states.length ∧
      CellUpdate.Consistent cells (endpoint before states) last := by
  induction states generalizing before image time with
  | nil => exact ⟨[], image, time, .nil before image time, rfl, consistent⟩
  | cons next rest ih =>
    have stepped := steps (before, next) List.mem_cons_self
    have fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ Proth120.romEnd := by
      unfold Proth120.step RV.stepAt at stepped
      split at stepped
      · assumption
      · cases stepped
    obtain ⟨spec, fetched, covered⟩ := supported (before, next) List.mem_cons_self
    have pcFits : before.pc.toNat + 4 < 4294967296 := lt_of_le_of_lt fetch.2 (by decide)
    have firstFits : time + 4 < 524288 * 524288 := by simp only [List.length_cons] at fits; omega
    let cert := spec.buildRow cells before image time consistent registers covered history pcFits aligned firstFits fetched next stepped
    have result := cert.step next stepped consistent cellsAligned aligned (by omega) fetch
    have laterHistory := CellSchedule.final_before image time ![.register cert.first,cert.second,cert.third] cert.value history
    obtain ⟨rows, last, finalTime, path, length, final⟩ := ih next cert.nextImage (time + 4)
      (fun edge member => steps edge (List.mem_cons_of_mem _ member))
      (fun edge member => supported edge (List.mem_cons_of_mem _ member)) result.2.2.2 laterHistory
      (by omega) (by simp only [List.length_cons] at fits; omega)
    exact ⟨cert.row :: rows, last, finalTime,
      .cons cert stepped result.1 result.2.1 result.2.2.1 aligned path, by simp only [List.length_cons, length], final⟩

end Airbender.Trace.Construction.CellRow
