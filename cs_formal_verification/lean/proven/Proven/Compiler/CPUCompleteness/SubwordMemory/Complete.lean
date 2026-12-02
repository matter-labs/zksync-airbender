module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.CompleteMode

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def InstructionForms (instruction : RV.Instr) : Prop :=
  ∃ (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32),
    (mode.store = false → rd ≠ 0) ∧ instruction = mode.instruction rd rs1 rs2 offset

theorem selected_forms (instruction : RV.Instr) (selected : Selected .subwordMemory instruction) : InstructionForms instruction := by
  obtain ⟨data,decoded,family⟩ := selected
  cases instruction
  case' op op rd rs1 rs2 => cases op <;> by_cases zero : rd = 0#5
  case' opImm op rd rs1 imm => cases op <;> by_cases zero : rd = 0#5 <;> by_cases amount : imm.toNat < 32
  case' lui rd imm => by_cases zero : rd = 0#5
  case' auipc rd imm => by_cases zero : rd = 0#5
  case' load n signed rd rs1 offset =>
    by_cases four : n = 4 <;> by_cases two : n = 2 <;> by_cases one : n = 1 <;>
      cases signed <;> by_cases zero : rd = 0#5
  case' store n rs2 rs1 offset => by_cases four : n = 4 <;> by_cases two : n = 2 <;> by_cases one : n = 1
  case' branch cond rs1 rs2 offset => cases cond
  case' rev8 rd rs1 => by_cases zero : rd = 0#5
  case' xorRot n rd rs1 => by_cases zero : rd = 0#5
  case' mop op rd rs1 rs2 => cases op <;> by_cases zero : rd = 0#5
  case' inputRead rd => by_cases zero : rd = 0#5
  case' delegate kind => cases kind
  all_goals simp_all [rvMachineDecoderFields,rvMachineExtraFields,RVMachineConfig.admitsDelegation,
    RVMachineConfig.arithmeticFamily,rvModularMask,rvReducedInstruction,
    
    Trace.rvPooledDecoderFields,Trace.rvDecoderFields,JumpBranchSlt.rvDecoderFields,
    ShiftBinop.rvDecoderFields,ShiftBinop.instructionFields,ShiftBinop.Operation.isShift,ShiftBinop.Operation.tag,
    MulDiv.rvDecoderFields,SubwordMemory.rvDecoderFields,Trace.arithmeticFields,Trace.pooledArithmeticFamily,
    DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,Option.some.injEq,Option.orElse]
  all_goals try subst data
  all_goals simp_all
  all_goals first
    | exact ⟨.lb,_,_,0,_,fun _ => by assumption,rfl⟩
    | exact ⟨.lbu,_,_,0,_,fun _ => by assumption,rfl⟩
    | exact ⟨.lh,_,_,0,_,fun _ => by assumption,rfl⟩
    | exact ⟨.lhu,_,_,0,_,fun _ => by assumption,rfl⟩
    | exact ⟨.sb,0,_,_,_,(fun impossible => by cases impossible),rfl⟩
    | exact ⟨.sh,0,_,_,_,(fun impossible => by cases impossible),rfl⟩

theorem complete : SubwordMemoryCompletenessClaim := by
  intro instruction selected before after time history premises
  obtain ⟨mode,rd,rs1,rs2,offset,nonzero,rfl⟩ := selected_forms instruction selected
  exact complete_mode mode rd rs1 rs2 offset nonzero before after time history premises

end Airbender.Compiler.CPUCompleteness.SubwordMemory
