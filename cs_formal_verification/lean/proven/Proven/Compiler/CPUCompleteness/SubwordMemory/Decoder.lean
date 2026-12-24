module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.State

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def decoderData (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : RVMachineDecoderData :=
  ⟨.pooled .subwordMemory,rs1.toNat,(if mode.store then rs2.toNat else 0),
    (if mode.store then 0 else rd.toNat),Arithmetic.Word.ofBitVec offset,mode.mask,0⟩

theorem decoder_fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : mode.store = false → rd ≠ 0) :
    rvMachineDecoderFields .unrolledFullUnsigned (mode.instruction rd rs1 rs2 offset) = some (decoderData mode rd rs1 rs2 offset) := by
  cases mode
  all_goals simp_all [decoderData,Mode.instruction,Mode.store,Mode.mask,Mode.byte,Mode.signed,
    rvMachineDecoderFields,rvMachineExtraFields,rvPooledDecoderFields,Trace.rvDecoderFields,
    JumpBranchSlt.rvDecoderFields,MulDiv.rvDecoderFields,ShiftBinop.rvDecoderFields,
    Airbender.SubwordMemory.rvDecoderFields,DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,Option.orElse]

theorem payload_fields (a b c d e f g h i : F) :
    NativePublicSetup.payload (.pooled .subwordMemory) #v[a,b,c,d,e,f,g,h,i] = [a,b,c,d,e,f,g,i,46] := rfl

theorem decoder_query (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    CPUWitnesses.SubwordMemory.sourceFields10
      (assignment mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) =
      NativePublicSetup.payload (.pooled .subwordMemory)
        (((decoderData mode rd rs1 rs2 offset).row before.pc).map (fun n : Nat => (n : F))) := by
  rw [decoder_view]
  simp only [RVMachineDecoderData.row]
  simp only [
    assignment_primary mode _ _ output 0 (by decide) (by decide),
    assignment_primary mode _ _ output 1 (by decide) (by decide),
    assignment_primary mode _ _ output 5 (by decide) (by decide),
    assignment_primary mode _ _ output 6 (by decide) (by decide),
    assignment_primary mode _ _ output 7 (by decide) (by decide),
    assignment_primary mode _ _ output 8 (by decide) (by decide),
    assignment_primary mode _ _ output 9 (by decide) (by decide),
    assignment_primary mode _ _ output 10 (by decide) (by decide),
    assignment_primary mode _ _ output 11 (by decide) (by decide),
    assignment_primary mode _ _ output 12 (by decide) (by decide)]
  cases mode
  all_goals norm_num [payload_fields,decoderData,
    primary,parameters,registers,Modular.FrameConstruction.Parameters.frame,
    stateArguments,Mode.store,Mode.mask,Mode.byte,Mode.signed,Arithmetic.Word.ofBitVec,Arithmetic.limbBase]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
