module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Comparison.FieldBindings
public import Proven.UnifiedReduced.Standard.Construction.Nop.FieldRow
public import Proven.Trace.Construction.FieldOrdinary

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
open Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem ordinary_fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) (nonzero : rd ≠ 0) :
    UnifiedReduced.rvDecoderFields (mode.instruction rd rs1 rs2 immediate) = some (fields mode rd rs1 rs2 immediate) := by
  cases mode <;> simp only [Mode.instruction, rvDecoderFields,
    rvNopWrite, rvWordFields, JumpBranchSlt.rvDecoderFields, ShiftBinop.rvDecoderFields,
    nonzero, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Construct the actual architectural source frame in either host field. -/
noncomputable def buildFieldRow (profile : Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32)
    (consistent : CellUpdate.Consistent cells before image)
    (covered : ∀ r, Cell.register r ∈ cells) (cellsAligned : ∀ cell ∈ cells, cell.Aligned)
    (history : TimedMemory.Before image time)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 immediate))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    FieldRow.Certificate profile cells before after image time := by
  by_cases zero : rd = 0
  · subst rd
    exact Nop.buildFieldRow profile cells before after image time (mode.instruction 0 rs1 rs2 immediate)
      consistent covered cellsAligned history pcFits aligned fits fetched (by cases mode <;> kernel_rfl) stepped
  let regs := registers mode rd rs1 rs2
  let previous := RegisterSchedule.previous image time regs
  let w := logicalWith profile before time previous mode rd rs1 rs2 immediate
  let value := output mode (arguments before rd rs1 rs2 immediate)
  let target := BitVec.ofNat 32 (cleanPC before.pc.toNat)
  have regConsistent := CellRow.register_consistent cells before image consistent covered
  apply FieldRow.ofOrdinary profile cells before after image time (regs 0) (.register (regs 1)) (.register (regs 2))
    value target w (fields mode rd rs1 rs2 immediate) (mode.instruction rd rs1 rs2 immediate)
    consistent cellsAligned aligned (by omega)
    (by intro i; fin_cases i <;> exact covered _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (ordinary_fields mode rd rs1 rs2 immediate zero) fetched stepped
  · intro equal
    exact (zero (Cell.register.inj equal)).elim
  · cases profile <;> cases mode <;> rfl
  · intro i member
    exact (register_columns_field profile before image time mode rd rs1 rs2 immediate regConsistent i member).trans
      (CellRow.register_columns image time regs value i member).symm
  · rfl
  · change (⟨((cleanLow (parameters before time _ mode rd rs1 rs2) : Nat),
      ((before.pc.toNat + 4) / 65536 : Nat)), Clock.encode (time + 4)⟩ : PCState.State profile.modulus) = _
    have bounds := clean_pc_bound before.pc.toNat pcFits
    have limbs := clean_pc_limbs (parameters before time
      (RegisterSchedule.previous image time (registers mode rd rs1 rs2)) mode rd rs1 rs2)
    simp only [target,PCState.boundary, PCState.encode, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bounds, Airbender.Arithmetic.limbBase]
    dsimp only [parameters, Modular.FrameConstruction.parameters] at limbs
    rw [limbs.1, limbs.2]
    rfl

  · exact source_holds (parameters before time previous mode rd rs1 rs2) pcFits aligned fits (RegisterSchedule.previous_earlier image time regs history)
      profile mode (arguments before rd rs1 rs2 immediate) (ROM.wordsRV before)
  · cases profile <;> cases mode <;> kernel_rfl
  · cases profile <;> cases mode <;> rfl
  · cases profile <;> cases mode <;> rfl

end Airbender.UnifiedReduced.Standard.Construction.Comparison
