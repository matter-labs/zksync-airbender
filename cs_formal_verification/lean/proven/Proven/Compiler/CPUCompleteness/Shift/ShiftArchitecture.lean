module
public import Proven.Compiler.CPUCompleteness.Shift.Data
public import Proven.Compiler.CPUCompleteness.Shift.Lookups

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem shiftArchitecture_fields (mode : Standard.Construction.Shift.Mode) (rd rs1 rs2 : RV.Reg) (value : Fin 32) (nonzero : rd ≠ 0) :
    rvMachineDecoderFields .unrolledFullUnsigned (mode.instruction rd rs1 rs2 value) = some (nativeData (Standard.Construction.Shift.fields mode rd rs1 rs2 value) mode.tag 1) := by
  change rd ≠ 0#5 at nonzero
  have immFits : value.val < 4294967296 := lt_trans value.isLt (by decide)
  cases mode
  all_goals simp [nativeData,Standard.Construction.Shift.fields,Standard.Construction.Shift.Mode.instruction,rvMachineDecoderFields,rvMachineExtraFields,
    rvPooledDecoderFields,Trace.rvDecoderFields,DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,JumpBranchSlt.rvDecoderFields,
    MulDiv.rvDecoderFields,ShiftBinop.rvDecoderFields,ShiftBinop.instructionFields,ShiftBinop.Operation.isShift,ShiftBinop.Operation.tag,
    nonzero,Option.orElse,Standard.Construction.Shift.Mode.secondRegister,Standard.Construction.Shift.Mode.readsSecond,
    Standard.Construction.Shift.Mode.immediate,Standard.Construction.Shift.Mode.tag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt immFits,value.isLt]

theorem shiftArchitecture_query (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Standard.Construction.Shift.Mode) (rd rs1 rs2 : RV.Reg) (value : Fin 32) :
    nativeDecoderQuery Airbender.ShiftBinop.importedConstraintsTraceColumns
      Airbender.ShiftBinop.importedConstraintsDecoderColumns
        (project (.shift) (Standard.Construction.Shift.logicalWith .babyBear before time previous mode rd rs1 rs2 value)) =
      ((nativeData (Standard.Construction.Shift.fields mode rd rs1 rs2 value) mode.tag 1).row before.pc).map (fun n : Nat => (n : F)) := by
  rw [decoder_query]
  cases mode <;> kernel_rfl

theorem shiftArchitecture_complete (mode : Standard.Construction.Shift.Mode) (rd rs1 rs2 : RV.Reg) (value : Fin 32) (nonzero : rd ≠ 0)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (mode.instruction rd rs1 rs2 value) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .shiftBinop (mode.instruction rd rs1 rs2 value) before after time history entry native := by
  let image := AddSub.initialImage before history
  let regs := Standard.Construction.Shift.registers mode rd rs1 rs2
  let previous := Construction.RegisterSchedule.previous image time regs
  let s := Standard.Construction.Shift.parameters before time previous mode rd rs1 rs2
  let a := Standard.Construction.Shift.arguments before rd rs1 rs2 value
  let cert := Standard.Construction.Shift.buildFieldRow .babyBear AddSub.registers before after image time mode rd rs1 rs2 value
    (AddSub.register_consistent before history) AddSub.register_mem AddSub.registers_aligned
    premises.history (AddSub.pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  have assignment : cert.assignment = Standard.Construction.Shift.assignment .babyBear mode s a := by
    dsimp only [cert]
    unfold Standard.Construction.Shift.buildFieldRow
    rw [dite_eq_right nonzero]
    rfl
  apply complete_of_frame (.shift) _ before after time history premises cert
    (by rw [assignment]; exact shift_compatible _ _ _) ?_ (nativeData (Standard.Construction.Shift.fields mode rd rs1 rs2 value) mode.tag 1) rfl
    (shiftArchitecture_fields mode rd rs1 rs2 value nonzero) ?_ ?_
  · dsimp only [cert]
    unfold Standard.Construction.Shift.buildFieldRow
    rw [dite_eq_right nonzero]
    cases mode <;> rfl
  · rw [assignment]
    exact shiftArchitecture_query before time previous mode rd rs1 rs2 value
  · intro program slot
    rw [assignment]
    exact shift_lookups before program mode s a slot

end Airbender.Compiler.CPUCompleteness.Shift
