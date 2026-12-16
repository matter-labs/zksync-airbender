module
public import Proven.Compiler.CPUCompleteness.MulDiv.State
public import Proven.Compiler.CPUCompleteness.Common.CellUpdate

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem agreement (mode : Mode) (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (premises : Inputs (mode.instruction rd rs1 rs2) before after time history) :
    after.pc = before.pc+4 ∧
      RV.Same after {Construction.CellUpdate.update before (.register rd)
        (output mode (stateArguments before rd rs1 rs2)).toBitVec with pc := after.pc,input := before.input} := by
  have actual := Construction.FieldAgreement.execution .babyBear before after _ premises.fetched premises.stepped
  have executed : RV.execAt RV.ROM_END before (mode.instruction rd rs1 rs2) = some after := actual.2.2
  rw [RV.execAt_default] at executed
  change some ((before.setReg rd (RV.alu mode.op (before.getReg rs1) (before.getReg rs2))).nextInstr) = some after at executed
  have value : (output mode (stateArguments before rd rs1 rs2)).toBitVec =
      RV.alu mode.op (before.getReg rs1) (before.getReg rs2) := output_bits mode _
  rw [← value] at executed
  obtain rfl := Option.some.inj executed.symm
  refine ⟨rfl,?_⟩
  have same := (Common.update_same_write before (.register rd)
    (output mode (stateArguments before rd rs1 rs2)).toBitVec).nextInstr
  simpa only [RV.State.nextInstr,Construction.CellUpdate.write,RV.State.setReg,Construction.CellUpdate.pc,Construction.CellUpdate.input] using same

end Airbender.Compiler.CPUCompleteness.MulDiv
