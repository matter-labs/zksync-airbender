module
public import Proven.Compiler.CPUCompleteness.MulDiv.State
public import Proven.Compiler.CPUCompleteness.MulDiv.Views

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def Mode.mask : Mode → Nat | .mul => 1 | .mulhu => 2 | .divu => 4 | .remu => 8

def decoderData (mode : Mode) (rd rs1 rs2 : RV.Reg) : RVMachineDecoderData :=
  ⟨.pooled .mulDiv,rs1.toNat,rs2.toNat,rd.toNat,⟨0,0⟩,mode.mask,0⟩

theorem decoder_fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0) :
    rvMachineDecoderFields .unrolledFullUnsigned (mode.instruction rd rs1 rs2) = some (decoderData mode rd rs1 rs2) := by
  change rd ≠ 0#5 at nonzero
  cases mode
  all_goals simp [decoderData,Mode.instruction,Mode.op,Mode.mask,
    rvMachineDecoderFields,rvMachineExtraFields,rvPooledDecoderFields,Trace.rvDecoderFields,
    JumpBranchSlt.rvDecoderFields,Airbender.MulDiv.rvDecoderFields,ShiftBinop.rvDecoderFields,
    Airbender.SubwordMemory.rvDecoderFields,DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,nonzero,Option.orElse]

theorem payload_fields (a b c d e f g h i : F) :
    NativePublicSetup.payload (.pooled .mulDiv) #v[a,b,c,d,e,f,g,h,i] = [a,b,c,d,e,f,g,i,46] := rfl

theorem decoder_query (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat) (rd rs1 rs2 : RV.Reg) :
    CPUWitnesses.MulDiv.sourceFields14
      (assignment mode (parameters before time history rd rs1 rs2) (stateArguments before rd rs1 rs2)) =
      NativePublicSetup.payload (.pooled .mulDiv)
        (((decoderData mode rd rs1 rs2).row before.pc).map (fun n : Nat => (n : F))) := by
  rw [fixed_view14]
  simp only [RVMachineDecoderData.row]
  simp only [assignment_primary mode _ _ 0 (by decide) (by decide),assignment_primary mode _ _ 1 (by decide) (by decide),
    assignment_primary mode _ _ 5 (by decide) (by decide),assignment_primary mode _ _ 6 (by decide) (by decide),
    assignment_primary mode _ _ 7 (by decide) (by decide),assignment_primary mode _ _ 8 (by decide) (by decide),
    assignment_primary mode _ _ 9 (by decide) (by decide),assignment_primary mode _ _ 10 (by decide) (by decide),
    assignment_primary mode _ _ 11 (by decide) (by decide),assignment_primary mode _ _ 12 (by decide) (by decide),
    assignment_primary mode _ _ 13 (by decide) (by decide)]
  cases mode
  all_goals norm_num [payload_fields,decoderData,primary,parameters,Modular.FrameConstruction.Parameters.frame,
    Mode.flag,Mode.mask,Arithmetic.limbBase]

end Airbender.Compiler.CPUCompleteness.MulDiv
