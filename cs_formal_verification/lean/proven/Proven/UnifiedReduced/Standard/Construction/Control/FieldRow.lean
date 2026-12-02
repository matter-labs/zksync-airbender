module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Control.FieldBindings
public import Proven.UnifiedReduced.Standard.Construction.Control.FieldConditions
public import Proven.Trace.Construction.FieldOrdinary
public import Proven.Trace.Construction.CellRegisters
public import Proven.UnifiedReduced.Standard.Construction.Control.Target

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem ordinary_fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    UnifiedReduced.rvDecoderFields (mode.instruction rd rs1 rs2 offset) = some (fields mode rd rs1 rs2 offset) := by
  cases mode <;> by_cases zero : rd = 0#5
  all_goals simp [Mode.instruction, rvDecoderFields, rvNopWrite, rvWordFields,
    JumpBranchSlt.rvDecoderFields, jumpFields, fields, Mode.firstRegister, Mode.secondRegister,
    Mode.destination, Mode.family, Mode.condition, Mode.tag, mask, zeroDestination, zero,
    Trace.DecoderData.mapFamily, JumpBranchSlt.Branch.rvFunct3]

/-- Construct the actual control-flow frame with its architectural target. -/
noncomputable def buildFieldRow (profile : Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (consistent : CellUpdate.Consistent cells before image)
    (covered : ∀ r, Cell.register r ∈ cells) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    FieldRow.Certificate profile cells before after image time := by
  let regs := registers mode rd rs1 rs2
  let previous := RegisterSchedule.previous image time regs
  let s := parameters before time previous mode rd rs1 rs2
  let a := arguments before mode rd rs1 rs2 offset
  let w := logicalWith profile before time previous mode rd rs1 rs2 offset
  let value := output mode (zeroDestination mode rd) s
  let targetWord := BitVec.ofNat 32 (cleanTarget mode s a)
  have regConsistent := CellRow.register_consistent cells before image consistent covered
  have alignedTarget := target_aligned_field profile before after time previous mode rd rs1 rs2 offset pcFits fetched stepped
  apply FieldRow.ofOrdinary profile cells before after image time (regs 0) (.register (regs 1)) (.register (regs 2))
    value targetWord w (fields mode rd rs1 rs2 offset) (mode.instruction rd rs1 rs2 offset)
    consistent cellsAligned aligned (by omega)
    (by intro i; fin_cases i <;> exact covered _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (ordinary_fields mode rd rs1 rs2 offset) fetched stepped
  · intro equal
    have zero := Cell.register.inj equal
    change mode.destination rd = 0 at zero
    simp [value,output,discarded,zeroDestination,zero]
  · rfl
  · intro i member
    exact (register_columns_field profile before image time mode rd rs1 rs2 offset regConsistent i member).trans
      (CellRow.register_columns image time regs value i member).symm
  · rfl
  · change (⟨(((target mode s a % 65536 - target mode s a % 65536 % 4 : Nat) : ZMod profile.modulus),
        ((target mode s a / 65536 : Nat) : ZMod profile.modulus)), Clock.encode (time + 4)⟩ : PCState.State profile.modulus) = _
    have bounds := clean_target_bound mode s a
    have limbs := clean_target_limbs mode s a
    simp only [targetWord,PCState.boundary,PCState.encode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bounds,
      Airbender.Arithmetic.limbBase,limbs.1,limbs.2]
  · exact source_holds s pcFits aligned fits (RegisterSchedule.previous_earlier image time regs history)
      profile mode (zeroDestination mode rd) a (ROM.wordsRV before) alignedTarget
  · dsimp only [w,logicalWith,fields]
    generalize zeroDestination mode rd = zero
    cases profile <;> cases mode <;> cases zero <;> kernel_rfl
  · rfl
  · rfl

end Airbender.UnifiedReduced.Standard.Construction.Control
