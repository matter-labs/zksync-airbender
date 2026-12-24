module
public import Proven.Compiler.CPUCompleteness.Jump.Frame
public import Proven.Compiler.CPUCompleteness.Jump.Compatibility
public import Proven.Compiler.CPUCompleteness.Jump.ControlLookups

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def controlMask (mode : Control.Mode) (rd : RV.Reg) : Nat :=
  match mode with
  | .jal => if Control.zeroDestination mode rd then 17 else 1
  | .jalr => if Control.zeroDestination mode rd then 18 else 2
  | _ => 24

def controlData (mode : Control.Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : RVMachineDecoderData :=
  ⟨.pooled .jumpBranchSlt,(mode.firstRegister rs1).toNat,(mode.secondRegister rs2).toNat,
    (mode.destination rd).toNat,Arithmetic.Word.ofBitVec offset,controlMask mode rd,mode.tag⟩

theorem control_fields (mode : Control.Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    rvMachineDecoderFields .unrolledFullUnsigned (mode.instruction rd rs1 rs2 offset) =
      some (controlData mode rd rs1 rs2 offset) := by
  cases mode <;> by_cases zero : rd = 0#5
  all_goals simp [controlData,controlMask,Control.zeroDestination,Control.Mode.instruction,rvMachineDecoderFields,rvMachineExtraFields,
    rvPooledDecoderFields,Trace.rvDecoderFields,DecoderData.mapFamily,
    RVMachineDecoderData.ofOrdinary,JumpBranchSlt.rvDecoderFields,JumpBranchSlt.Branch.rvFunct3,
    Control.Mode.firstRegister,Control.Mode.secondRegister,Control.Mode.destination,Control.Mode.family,
    Control.Mode.tag,Control.Mode.condition,zero,Option.orElse]

theorem control_query (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Control.Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    nativeDecoderQuery Airbender.JumpBranchSlt.importedConstraintsTraceColumns
      Airbender.JumpBranchSlt.importedConstraintsDecoderColumns
        (project (controlMode mode) (Control.logicalWith .babyBear before time previous mode rd rs1 rs2 offset)) =
      ((controlData mode rd rs1 rs2 offset).row before.pc).map (fun n : Nat => (n : F)) := by
  rw [decoder_query]
  unfold Control.logicalWith controlData controlMask
  generalize Control.zeroDestination mode rd = zero
  cases mode <;> cases zero <;> kernel_rfl

theorem control_complete (mode : Control.Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (mode.instruction rd rs1 rs2 offset) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .jumpBranchSlt (mode.instruction rd rs1 rs2 offset) before after time history entry native := by
  let image := AddSub.initialImage before history
  let regs := Control.registers mode rd rs1 rs2
  let previous := Construction.RegisterSchedule.previous image time regs
  let s := Control.parameters before time previous mode rd rs1 rs2
  let args := Control.arguments before mode rd rs1 rs2 offset
  let cert := Control.buildFieldRow .babyBear AddSub.registers before after image time mode rd rs1 rs2 offset
    (AddSub.register_consistent before history) AddSub.register_mem AddSub.registers_aligned
    premises.history (AddSub.pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  have assignment : cert.assignment = Control.assignment .babyBear mode (Control.zeroDestination mode rd) s args := rfl
  apply complete_of_frame (controlMode mode) _ before after time history premises cert
    (by rw [assignment]; exact control_compatible _ _ _ _) ?_ (controlData mode rd rs1 rs2 offset) rfl
    (control_fields mode rd rs1 rs2 offset) ?_ ?_
  · cases mode <;> rfl
  · exact control_query before time previous mode rd rs1 rs2 offset
  · intro program
    rw [assignment]
    exact ⟨control_zero before program _ mode _ s args,control_sign before program _ mode _ s args,
      control_conditional before program _ mode _ s args (AddSub.pc_fits premises),
      control_cleanup before program _ mode _ s args⟩

end Airbender.Compiler.CPUCompleteness.Jump
