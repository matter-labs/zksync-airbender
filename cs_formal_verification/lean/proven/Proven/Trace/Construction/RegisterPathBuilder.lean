module
public import Proven.Trace.Construction.RegisterInstructions
public import Proven.Trace.Construction.RegisterPath
public import Proven.Trace.Construction.Execution

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct the complete native row path by following the actual execution.
    Only fetched instruction support, clock capacity and the architectural
    register-image invariant enter; row acceptance is produced by constructors. -/
theorem build_path (states : List RV.State) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (steps : ∀ edge ∈ links before states, Proth120.step edge.1 = some edge.2)
    (supported : ∀ edge ∈ links before states, DecodedInstruction edge.1)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (history : TimedMemory.Before image time) (aligned : time % 4 = 0)
    (fits : time + 4 * states.length < 524288 * 524288) :
    ∃ rows last finalTime, Path before image time rows (endpoint before states) last finalTime ∧
      rows.length = states.length ∧
      (∀ r, (last (.register r)).2 = (endpoint before states).getReg r) := by
  induction states generalizing before image time with
  | nil => exact ⟨[], image, time, .nil before image time, rfl, consistent⟩
  | cons next rest ih =>
    have stepped := steps (before, next) List.mem_cons_self
    have fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ Proth120.romEnd := by
      unfold Proth120.step RV.stepAt at stepped
      split at stepped
      · assumption
      · cases stepped
    obtain ⟨spec, fetched⟩ := supported (before, next) List.mem_cons_self
    have pcFits : before.pc.toNat + 4 < 4294967296 := lt_of_le_of_lt fetch.2 (by decide)
    have firstFits : time + 4 < 524288 * 524288 := by simp only [List.length_cons] at fits; omega
    let cert := spec.buildRow before image time consistent history pcFits aligned firstFits fetched next stepped
    have result := cert.step next stepped consistent aligned (by omega) fetch
    have laterHistory := RegisterSchedule.final_before image time cert.regs cert.value history
    obtain ⟨rows, last, finalTime, path, length, final⟩ := ih next cert.nextImage (time + 4)
      (fun edge member => steps edge (List.mem_cons_of_mem _ member))
      (fun edge member => supported edge (List.mem_cons_of_mem _ member)) result.2.2.2 laterHistory
      (by omega) (by simp only [List.length_cons] at fits; omega)
    exact ⟨cert.row :: rows, last, finalTime,
      .cons cert stepped result.1 result.2.1 aligned path, by simp only [List.length_cons, length], final⟩

end Airbender.Trace.Construction.RegisterRow
