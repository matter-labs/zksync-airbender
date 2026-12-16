module
public import Proven.Trace.Construction.UnifiedCycleInstructions
public import Proven.Trace.Construction.UnifiedCyclePath
public import Proven.Trace.Construction.Execution

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedCycle
open Arithmetic UnifiedReduced Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Follow successful architectural steps and construct both the native CPU
    frames and the participating worker certificates. The support domain
    mentions only architectural instructions, ABI data and address coverage. -/
theorem build_path (cells : List Cell) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (registers : ∀ reg, Cell.register reg ∈ cells) (states : List RV.State) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (steps : ∀ edge ∈ links before states, RV.stepAt RV.ROM_END edge.1 = some edge.2)
    (supported : ∀ edge ∈ links before states, Supported cells edge.1)
    (consistent : CellUpdate.Consistent cells before image)
    (history : TimedMemory.Before image time) (aligned : time%4 = 0)
    (fits : time+4*states.length < 524288*524288) :
    ∃ rows workers last finalTime, Path cells before image time rows workers (endpoint before states) last finalTime ∧
      rows.length = states.length ∧ CellUpdate.Consistent cells (endpoint before states) last ∧
      rows.map (fun row => row.start.word.toBitVec) = (links before states).map (fun edge => edge.1.pc) := by
  induction states generalizing before image time with
  | nil => exact ⟨[],[],image,time,.nil before image time,rfl,consistent,rfl⟩
  | cons next rest ih =>
    have stepped := steps (before,next) List.mem_cons_self
    have fetch : before.pc.toNat%4 = 0 ∧ before.pc.toNat+4 ≤ RV.ROM_END := by
      unfold RV.stepAt at stepped
      split at stepped
      · assumption
      · cases stepped
    obtain ⟨spec,fetched,covered⟩ := supported (before,next) List.mem_cons_self
    have pcFits : before.pc.toNat+4 < 4294967296 := by
      have bound : RV.ROM_END < 4294967296 := by decide
      omega
    have firstFits : time+4 < 524288*524288 := by simp only [List.length_cons] at fits; omega
    let cert := instruction spec cells before next image time consistent registers covered cellsAligned history pcFits aligned firstFits fetched stepped
    have result := cert.consistent_next consistent cellsAligned (registers 0)
    have laterHistory := cert.before_next history
    obtain ⟨rows,workers,last,finalTime,path,length,final,pcs⟩ := ih next cert.nextImage (time+4)
      (fun edge member => steps edge (List.mem_cons_of_mem _ member))
      (fun edge member => supported edge (List.mem_cons_of_mem _ member)) result laterHistory
      (by omega) (by simp only [List.length_cons] at fits; omega)
    refine ⟨cert.row::rows,cert.workers++workers,last,finalTime,.cons cert stepped aligned path,
      by simp only [List.length_cons,length],final,?_⟩
    simp only [List.map_cons,links,pcs,cert.start,FieldRow.boundary_word]

end Airbender.Trace.Construction.UnifiedCycle
