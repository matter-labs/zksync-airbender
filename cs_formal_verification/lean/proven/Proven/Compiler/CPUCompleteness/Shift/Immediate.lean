module
public import Proven.Compiler.CPUCompleteness.Shift.Data
public import Proven.Compiler.CPUCompleteness.Shift.Lookups

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem immediate_fields (mode : Binary.Mode) (rd rs1 : RV.Reg) (value : BitVec 32) (nonzero : rd ≠ 0) :
    rvMachineDecoderFields .unrolledFullUnsigned (BinaryImmediate.instruction mode rd rs1 value) = some (nativeData (BinaryImmediate.fields mode rd rs1 value) mode.tableTag 2) := by
  change rd ≠ 0#5 at nonzero
  cases mode
  all_goals simp [nativeData,BinaryImmediate.fields,BinaryImmediate.instruction,rvMachineDecoderFields,rvMachineExtraFields,
    rvPooledDecoderFields,Trace.rvDecoderFields,DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,JumpBranchSlt.rvDecoderFields,
    MulDiv.rvDecoderFields,ShiftBinop.rvDecoderFields,ShiftBinop.instructionFields,ShiftBinop.Operation.isShift,ShiftBinop.Operation.tag,
    Binary.Mode.tableTag,nonzero,Option.orElse,ShiftBinop.binaryImmediate]

theorem immediate_query (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Binary.Mode) (rd rs1 : RV.Reg) (value : BitVec 32) :
    nativeDecoderQuery Airbender.ShiftBinop.importedConstraintsTraceColumns
      Airbender.ShiftBinop.importedConstraintsDecoderColumns
        (project (binaryMode mode) (BinaryImmediate.logicalWith .babyBear before time previous mode rd rs1 value)) =
      ((nativeData (BinaryImmediate.fields mode rd rs1 value) mode.tableTag 2).row before.pc).map (fun n : Nat => (n : F)) := by
  rw [decoder_query]
  cases mode <;> kernel_rfl

theorem immediate_complete (mode : Binary.Mode) (rd rs1 : RV.Reg) (value : BitVec 32) (nonzero : rd ≠ 0)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (BinaryImmediate.instruction mode rd rs1 value) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .shiftBinop (BinaryImmediate.instruction mode rd rs1 value) before after time history entry native := by
  let image := AddSub.initialImage before history
  let regs := BinaryImmediate.registers rd rs1
  let previous := Construction.RegisterSchedule.previous image time regs
  let s := BinaryImmediate.parameters before time previous rd rs1
  let a := BinaryImmediate.arguments before rd rs1 value
  let cert := BinaryImmediate.buildFieldRow .babyBear AddSub.registers before after image time mode rd rs1 value
    (AddSub.register_consistent before history) AddSub.register_mem AddSub.registers_aligned
    premises.history (AddSub.pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  have assignment : cert.assignment = BinaryImmediate.assignment .babyBear mode s a := by
    dsimp only [cert]
    unfold BinaryImmediate.buildFieldRow
    rw [dite_eq_right nonzero]
    rfl
  apply complete_of_frame (binaryMode mode) _ before after time history premises cert
    (by rw [assignment]; exact immediate_compatible _ _ _) ?_ (nativeData (BinaryImmediate.fields mode rd rs1 value) mode.tableTag 2) rfl
    (immediate_fields mode rd rs1 value nonzero) ?_ ?_
  · dsimp only [cert]
    unfold BinaryImmediate.buildFieldRow
    rw [dite_eq_right nonzero]
    cases mode <;> rfl
  · rw [assignment]
    exact immediate_query before time previous mode rd rs1 value
  · intro program slot
    rw [assignment]
    exact immediate_lookups before program mode s a slot

end Airbender.Compiler.CPUCompleteness.Shift
