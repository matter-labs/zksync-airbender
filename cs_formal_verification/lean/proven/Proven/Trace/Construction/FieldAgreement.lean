module
public import Proven.Trace.Construction.CellBounds
public import Proven.UnifiedReduced.RV.Dispatch

@[expose] public section
namespace Airbender.Trace.Construction.FieldAgreement
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- A successful architectural step supplies its own fetch guard and exact
    execution, at the selected host's ROM boundary. -/
theorem execution (profile : Standard.Profile) (before after : RV.State) (instruction : RV.Instr)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ profile.romLimbs * 65536 ∧
      RV.execAt (profile.romLimbs * 65536) before instruction = some after := by
  unfold RV.stepAt at stepped
  split at stepped
  · rename_i guard
    rw [fetched] at stepped
    exact ⟨guard.1,guard.2,stepped⟩
  · cases stepped

/-- The shared instruction theorem identifies a constructed cell update with
    the actual successful execution, for either host. -/
theorem ordinary (profile : Standard.Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time epoch : Nat) (first : RV.Reg) (second third : Cell) (value : BitVec 32)
    (w : Nat → ZMod profile.modulus) (entry : UnifiedReduced.RVProgramEntry) (instruction : RV.Instr)
    (consistent : CellUpdate.Consistent cells before image)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (same : ∀ i ∈ CellView.columns, w i = (CellTokens.view image time first second third value).bank i)
    (inside : ∀ i : Fin 3, (![.register first,second,third] : Fin 3 → Cell) i ∈ cells)
    (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment w)
      (Standard.importedConstraints profile (Setup.tableWith (ROM.wordsRV before))))
    (active : w 4 = 1) (query : UnifiedReduced.decoderQuery w = entry.query)
    (fields : UnifiedReduced.rvDecoderFields instruction = some entry.data)
    (decodes : RV.decode entry.bits = some instruction) (pc : before.pc = entry.pc)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    RV.Same after { CellUpdate.update before third value with
      pc := (Arithmetic.Word.mk (w 30).val (w 31).val).toBitVec } := by
  have exec := execution profile before after instruction fetched stepped
  have bounds := CellView.bounded w _ same
  have facts : Standard.Proofs.RV.RowFacts profile (ROM.wordsRV before) cells epoch w before
      (CellUpdate.update before third value) entry instruction := {
    core := core
    active := active
    query := query
    fields := fields
    decodes := decodes
    pc := pc
    pcAligned := by rw [← pc]; exact exec.1
    leftBound := bounds.1
    rightBound := bounds.2.1
    oldBound := bounds.2.2
    history := CellEvents.history cells before image time epoch first second third value w
      consistent aligned fits same inside
    cellsAligned := cellsAligned
    romImage := rfl }
  obtain ⟨next,step,result⟩ := Standard.Proofs.RV.row_step_field profile facts
  rw [exec.2.2] at step
  obtain rfl := Option.some.inj step
  exact result

end Airbender.Trace.Construction.FieldAgreement
