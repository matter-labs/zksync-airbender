module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Rotate.FieldBindings
public import Proven.UnifiedReduced.Standard.Construction.Nop.FieldRow
public import Proven.Trace.Construction.FieldOrdinary

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
open Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem ordinary_fields (kind : Fin 4) (rd rs1 : RV.Reg) (nonzero : rd ≠ 0) :
    UnifiedReduced.rvDecoderFields (instruction kind rd rs1) = some (fields kind rd rs1) := by
  fin_cases kind <;> simp only [instruction, mop, rvDecoderFields,
    rvNopWrite, rvWordFields, JumpBranchSlt.rvDecoderFields, ShiftBinop.rvDecoderFields,
    nonzero, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Construct the actual architectural source frame in either host field. -/
noncomputable def buildFieldRow (profile : Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (kind : Fin 4) (rd rs1 : RV.Reg)
    (consistent : CellUpdate.Consistent cells before image)
    (covered : ∀ r, Cell.register r ∈ cells) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction kind rd rs1))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    FieldRow.Certificate profile cells before after image time := by
  by_cases zero : rd = 0
  · subst rd
    exact Nop.buildFieldRow profile cells before after image time (instruction kind 0 rs1)
      consistent covered cellsAligned history pcFits aligned fits fetched (by fin_cases kind <;> kernel_rfl) stepped
  let regs := registers rd rs1
  let previous := RegisterSchedule.previous image time regs
  let w := logicalWith profile before time previous kind rd rs1
  let value := output kind (arguments before rd rs1)
  let target := BitVec.ofNat 32 (before.pc.toNat + 4)
  have regConsistent := CellRow.register_consistent cells before image consistent covered
  apply FieldRow.ofOrdinary profile cells before after image time (regs 0) (.register (regs 1)) (.register (regs 2))
    value target w (fields kind rd rs1) (instruction kind rd rs1)
    consistent cellsAligned aligned (by omega)
    (by intro i; fin_cases i <;> exact covered _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (ordinary_fields kind rd rs1 zero) fetched stepped
  · intro equal
    exact (zero (Cell.register.inj equal)).elim
  · cases profile <;> fin_cases kind <;> rfl
  · intro i member
    exact (register_columns_field profile before image time kind rd rs1 regConsistent i member).trans
      (CellRow.register_columns image time regs value i member).symm
  · rfl
  · change (⟨(((before.pc.toNat + 4) % 65536 : Nat), ((before.pc.toNat + 4) / 65536 : Nat)),
      Clock.encode (time + 4)⟩ : PCState.State profile.modulus) = _
    simp only [target,PCState.boundary, PCState.encode, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt pcFits, Airbender.Arithmetic.limbBase]

  · exact source_holds (parameters before time previous rd rs1) pcFits aligned fits (RegisterSchedule.previous_earlier image time regs history)
      profile kind (arguments before rd rs1) (ROM.wordsRV before)
  · cases profile <;> fin_cases kind <;> kernel_rfl
  · cases profile <;> fin_cases kind <;> rfl
  · cases profile <;> fin_cases kind <;> rfl

end Airbender.UnifiedReduced.Standard.Construction.Rotate
