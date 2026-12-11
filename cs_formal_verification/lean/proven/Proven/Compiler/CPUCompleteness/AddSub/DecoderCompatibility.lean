module
public import Proven.Compiler.CPUCompleteness.AddSub.Memory
public import Proven.Trace.Machine.Selectors

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem decoder_rows (instruction : RV.Instr) (left right : RVMachineDecoderData)
    (a : rvMachineDecoderFields .unified instruction = some left)
    (b : rvMachineDecoderFields .unrolledFullUnsigned instruction = some right)
    (selected : right.family = .pooled .addSub) :
    (∀ pc, left.row pc = right.row pc) ∧ left.mask < 512 := by
  cases instruction
  case' op op rd rs1 rs2 => cases op <;> by_cases zero : rd = 0
  case' opImm op rd rs1 imm => cases op <;> by_cases zero : rd = 0
  case' lui rd imm => by_cases zero : rd = 0
  case' auipc rd imm => by_cases zero : rd = 0
  case' load n signed rd rs1 offset =>
    by_cases four : n = 4 <;> by_cases two : n = 2 <;> by_cases one : n = 1 <;>
      cases signed <;> by_cases zero : rd = 0
  case' store n rs2 rs1 offset => by_cases four : n = 4 <;> by_cases two : n = 2 <;> by_cases one : n = 1
  case' branch cond rs1 rs2 offset => cases cond
  case' rev8 rd rs1 => by_cases zero : rd = 0
  case' xorRot n rd rs1 => by_cases zero : rd = 0
  case' mop op rd rs1 rs2 => cases op <;> by_cases zero : rd = 0
  case' inputRead rd => by_cases zero : rd = 0
  case' delegate kind => cases kind
  all_goals simp_all [rvMachineDecoderFields, rvMachineExtraFields,
    RVMachineConfig.admitsDelegation, RVMachineConfig.arithmeticFamily,
    rvModularMask, rvReducedInstruction, 
    UnifiedReduced.rvDecoderFields, UnifiedReduced.rvNopWrite, UnifiedReduced.rvWordFields,
    UnifiedReduced.rvCustomFields, Trace.rvPooledDecoderFields, Trace.rvDecoderFields,
    JumpBranchSlt.rvDecoderFields, ShiftBinop.rvDecoderFields, ShiftBinop.instructionFields, MulDiv.rvDecoderFields,
    SubwordMemory.rvDecoderFields, Trace.arithmeticFields, Trace.pooledArithmeticFamily,
    DecoderData.mapFamily, RVMachineDecoderData.ofOrdinary,
    UnifiedReduced.rvNopFields, Option.some.injEq, Option.orElse]
  all_goals try split_ifs at a b
  all_goals try simp_all
  all_goals try (subst left; subst right)
  all_goals simp_all [RVMachineDecoderData.row,Arithmetic.Word.ofBitVec,Arithmetic.limbBase]

end Airbender.Compiler.CPUCompleteness.AddSub
