module
public import Proven.Compiler.CPUCompleteness.Shift.Data
public import Proven.Compiler.CPUCompleteness.Shift.Lookups

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem binary_fields (mode : Binary.Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0) :
    rvMachineDecoderFields .unrolledFullUnsigned (mode.instruction rd rs1 rs2) = some (nativeData (Binary.fields mode rd rs1 rs2) mode.tableTag 2) := by
  change rd ≠ 0#5 at nonzero
  cases mode
  all_goals simp [nativeData,Binary.fields,Binary.Mode.instruction,rvMachineDecoderFields,rvMachineExtraFields,
    rvPooledDecoderFields,Trace.rvDecoderFields,DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,JumpBranchSlt.rvDecoderFields,
    MulDiv.rvDecoderFields,ShiftBinop.rvDecoderFields,ShiftBinop.instructionFields,ShiftBinop.Operation.isShift,ShiftBinop.Operation.tag,
    Binary.Mode.tableTag,nonzero,Option.orElse]

theorem binary_query (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Binary.Mode) (rd rs1 rs2 : RV.Reg) :
    nativeDecoderQuery Airbender.ShiftBinop.importedConstraintsTraceColumns
      Airbender.ShiftBinop.importedConstraintsDecoderColumns
        (project (binaryMode mode) (Binary.logicalWith .babyBear before time previous mode rd rs1 rs2)) =
      ((nativeData (Binary.fields mode rd rs1 rs2) mode.tableTag 2).row before.pc).map (fun n : Nat => (n : F)) := by
  rw [decoder_query]
  cases mode <;> kernel_rfl

theorem binary_complete (mode : Binary.Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (mode.instruction rd rs1 rs2) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .shiftBinop (mode.instruction rd rs1 rs2) before after time history entry native := by
  let image := AddSub.initialImage before history
  let regs := Binary.registers rd rs1 rs2
  let previous := Construction.RegisterSchedule.previous image time regs
  let s := Binary.parameters before time previous rd rs1 rs2
  let a := Binary.arguments before rd rs1 rs2
  let cert := Binary.buildFieldRow .babyBear AddSub.registers before after image time mode rd rs1 rs2
    (AddSub.register_consistent before history) AddSub.register_mem AddSub.registers_aligned
    premises.history (AddSub.pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  have assignment : cert.assignment = Binary.assignment .babyBear mode s a := by
    dsimp only [cert]
    unfold Binary.buildFieldRow
    rw [dite_eq_right nonzero]
    rfl
  apply complete_of_frame (binaryMode mode) _ before after time history premises cert
    (by rw [assignment]; exact binary_compatible _ _ _) ?_ (nativeData (Binary.fields mode rd rs1 rs2) mode.tableTag 2) rfl
    (binary_fields mode rd rs1 rs2 nonzero) ?_ ?_
  · dsimp only [cert]
    unfold Binary.buildFieldRow
    rw [dite_eq_right nonzero]
    cases mode <;> rfl
  · rw [assignment]
    exact binary_query before time previous mode rd rs1 rs2
  · intro program slot
    rw [assignment]
    exact binary_lookups before program mode s a slot

end Airbender.Compiler.CPUCompleteness.Shift
