module
public import Proven.Compiler.CPUCompleteness.Jump.Frame
public import Proven.Compiler.CPUCompleteness.Jump.Compatibility
public import Proven.Compiler.CPUCompleteness.Jump.ComparisonLookups

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def comparisonData (mode : Comparison.Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) : RVMachineDecoderData :=
  ⟨.pooled .jumpBranchSlt,rs1.toNat,(if mode.immediate then 0 else rs2.toNat),rd.toNat,
    (if mode.immediate then Arithmetic.Word.ofBitVec immediate else ⟨0,0⟩),4,mode.tag⟩

theorem comparison_fields (mode : Comparison.Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) (nonzero : rd ≠ 0) :
    rvMachineDecoderFields .unrolledFullUnsigned (mode.instruction rd rs1 rs2 immediate) =
      some (comparisonData mode rd rs1 rs2 immediate) := by
  change rd ≠ 0#5 at nonzero
  cases mode
  all_goals simp [comparisonData,Comparison.Mode.instruction,Comparison.Mode.immediate,Comparison.Mode.tag,
    rvMachineDecoderFields,rvMachineExtraFields,rvPooledDecoderFields,Trace.rvDecoderFields,
    DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,
    JumpBranchSlt.rvDecoderFields,nonzero,Option.orElse]

theorem comparison_query (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Comparison.Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) :
    nativeDecoderQuery Airbender.JumpBranchSlt.importedConstraintsTraceColumns
      Airbender.JumpBranchSlt.importedConstraintsDecoderColumns
        (project .slt (Comparison.logicalWith .babyBear before time previous mode rd rs1 rs2 immediate)) =
      ((comparisonData mode rd rs1 rs2 immediate).row before.pc).map (fun n : Nat => (n : F)) := by
  rw [decoder_query]
  cases mode <;> kernel_rfl

theorem comparison_complete (mode : Comparison.Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) (nonzero : rd ≠ 0)
    (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (premises : Inputs (mode.instruction rd rs1 rs2 immediate) before after time history) :
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .jumpBranchSlt (mode.instruction rd rs1 rs2 immediate) before after time history entry native := by
  let image := AddSub.initialImage before history
  let regs := Comparison.registers mode rd rs1 rs2
  let previous := Construction.RegisterSchedule.previous image time regs
  let s := Comparison.parameters before time previous mode rd rs1 rs2
  let args := Comparison.arguments before rd rs1 rs2 immediate
  let cert := Comparison.buildFieldRow .babyBear AddSub.registers before after image time mode rd rs1 rs2 immediate
    (AddSub.register_consistent before history) AddSub.register_mem AddSub.registers_aligned
    premises.history (AddSub.pc_fits premises) premises.clock premises.capacity premises.fetched premises.stepped
  have assignment : cert.assignment = Comparison.assignment .babyBear mode s args := by
    dsimp only [cert]
    unfold Comparison.buildFieldRow
    rw [dite_eq_right nonzero]
    rfl
  apply complete_of_frame .slt _ before after time history premises cert
    (by rw [assignment]; exact comparison_compatible _ _ _) ?_ (comparisonData mode rd rs1 rs2 immediate) rfl
    (comparison_fields mode rd rs1 rs2 immediate nonzero) ?_ ?_
  · dsimp only [cert]
    unfold Comparison.buildFieldRow
    rw [dite_eq_right nonzero]
    cases mode <;> rfl
  · rw [assignment]
    exact comparison_query before time previous mode rd rs1 rs2 immediate
  · intro program
    rw [assignment]
    exact ⟨comparison_zero before program _ mode s args,comparison_sign before program _ mode s args,
      comparison_conditional before program _ mode s args,comparison_cleanup before program _ mode s args⟩

end Airbender.Compiler.CPUCompleteness.Jump
