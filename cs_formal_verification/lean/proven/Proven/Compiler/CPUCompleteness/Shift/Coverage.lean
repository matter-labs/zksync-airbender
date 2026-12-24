module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.Shift.Binary
public import Proven.Compiler.CPUCompleteness.Shift.Immediate
public import Proven.Compiler.CPUCompleteness.Shift.ShiftArchitecture

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open Trace NativeArithmetic UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def InstructionForms (instruction : RV.Instr) : Prop :=
  (∃ (mode : Binary.Mode) (rd rs1 rs2 : RV.Reg), rd ≠ 0 ∧ instruction = mode.instruction rd rs1 rs2) ∨
  (∃ (mode : Binary.Mode) (rd rs1 : RV.Reg) (value : BitVec 32), rd ≠ 0 ∧ instruction = BinaryImmediate.instruction mode rd rs1 value) ∨
  (∃ (mode : Standard.Construction.Shift.Mode) (rd rs1 rs2 : RV.Reg) (value : Fin 32), rd ≠ 0 ∧ instruction = mode.instruction rd rs1 rs2 value)

theorem selected_forms (instruction : RV.Instr) (selected : Selected .shiftBinop instruction) : InstructionForms instruction := by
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
    | exact Or.inl ⟨.xor,_,_,_,by assumption,rfl⟩
    | exact Or.inl ⟨.or,_,_,_,by assumption,rfl⟩
    | exact Or.inl ⟨.and,_,_,_,by assumption,rfl⟩
    | exact Or.inr (Or.inl ⟨.xor,_,_,_,by assumption,rfl⟩)
    | exact Or.inr (Or.inl ⟨.or,_,_,_,by assumption,rfl⟩)
    | exact Or.inr (Or.inl ⟨.and,_,_,_,by assumption,rfl⟩)
    | exact Or.inr (Or.inr ⟨.sll,_,_,_,0,by assumption,rfl⟩)
    | exact Or.inr (Or.inr ⟨.srl,_,_,_,0,by assumption,rfl⟩)
    | exact Or.inr (Or.inr ⟨.sra,_,_,_,0,by assumption,rfl⟩)
    | exact Or.inr (Or.inr ⟨.rev8,_,_,0,0,by assumption,rfl⟩)
    | solve | refine Or.inr (Or.inr ⟨.slli,rd,rs1,0,⟨imm.toNat,amount⟩,zero,?_⟩); simp [Standard.Construction.Shift.Mode.instruction]
    | solve | refine Or.inr (Or.inr ⟨.srli,rd,rs1,0,⟨imm.toNat,amount⟩,zero,?_⟩); simp [Standard.Construction.Shift.Mode.instruction]
    | solve | refine Or.inr (Or.inr ⟨.srai,rd,rs1,0,⟨imm.toNat,amount⟩,zero,?_⟩); simp [Standard.Construction.Shift.Mode.instruction]

end Airbender.Compiler.CPUCompleteness.Shift
