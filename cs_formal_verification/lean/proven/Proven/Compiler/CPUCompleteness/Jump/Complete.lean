module
public import Proven.Compiler.CPUCompleteness.Jump.Control
public import Proven.Compiler.CPUCompleteness.Jump.Comparison

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem jump_complete : JumpCompletenessClaim := by
  intro indirect rd rs1 offset before after time history premises
  cases indirect
  · exact control_complete .jal rd rs1 0 offset before after time history premises
  · exact control_complete .jalr rd rs1 0 offset before after time history premises

theorem branch_complete : BranchCompletenessClaim := by
  intro condition rs1 rs2 offset before after time history premises
  cases condition
  · exact control_complete .beq 0 rs1 rs2 offset before after time history premises
  · exact control_complete .bne 0 rs1 rs2 offset before after time history premises
  · exact control_complete .blt 0 rs1 rs2 offset before after time history premises
  · exact control_complete .bge 0 rs1 rs2 offset before after time history premises
  · exact control_complete .bltu 0 rs1 rs2 offset before after time history premises
  · exact control_complete .bgeu 0 rs1 rs2 offset before after time history premises

theorem comparison_complete_claim : ComparisonCompletenessClaim := by
  intro unsigned immediate rd rs1 rs2 value nonzero before after time history premises
  cases unsigned <;> cases immediate
  · exact comparison_complete .slt rd rs1 rs2 value nonzero before after time history premises
  · exact comparison_complete .slti rd rs1 rs2 value nonzero before after time history premises
  · exact comparison_complete .sltu rd rs1 rs2 value nonzero before after time history premises
  · exact comparison_complete .sltiu rd rs1 rs2 value nonzero before after time history premises

end Airbender.Compiler.CPUCompleteness.Jump
