module
public import Proven.Trace.Construction.FieldRegisterInstructions
public import Proven.UnifiedReduced.Standard.Construction.Memory.FieldRow
public import Proven.UnifiedReduced.Standard.Construction.CSR.FieldRow

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable def instruction (spec : CellRow.Instruction) (profile : Standard.Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat)
    (consistent : CellUpdate.Consistent cells before image) (registers : ∀ r, Cell.register r ∈ cells)
    (covered : spec.Covered cells before) (cellsAligned : ∀ cell ∈ cells, cell.Aligned) (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some spec.instruction)
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) : Certificate profile cells before after image time := by
  cases spec with
  | register spec =>
    exact registerInstruction spec profile cells before after image time consistent registers cellsAligned
      history pcFits aligned fits fetched stepped
  | csr read r =>
    exact Standard.Construction.CSR.buildFieldRow profile cells before after image time read r covered
      consistent registers history pcFits aligned fits fetched stepped
  | memory store rd rs1 rs2 offset =>
    by_cases discard : store = false ∧ rd = 0
    · obtain ⟨rfl, rfl⟩ := discard
      exact Standard.Construction.Nop.buildFieldRow profile cells before after image time
        (Standard.Construction.Memory.instruction false 0 rs1 rs2 offset) consistent registers cellsAligned
        history pcFits aligned fits fetched (by rfl) stepped
    · have nonzero : store = false → rd ≠ 0 := by tauto
      have ram : Cell.ram (Standard.Construction.Memory.addressWord before rs1 offset) ∈ cells :=
        (show (store = false ∧ rd = 0) ∨ _ from covered).resolve_left discard
      have inside : ∀ i, Standard.Construction.Memory.ports before store rd rs1 rs2 offset i ∈ cells := by
        intro i
        fin_cases i
        · exact registers _
        · cases store
          · exact ram
          · exact registers _
        · cases store
          · exact registers _
          · exact ram
      exact Standard.Construction.Memory.buildFieldRow profile cells before after image time store rd rs1 rs2 offset
        nonzero consistent inside cellsAligned history pcFits aligned fits fetched stepped

end Airbender.Trace.Construction.FieldRow
