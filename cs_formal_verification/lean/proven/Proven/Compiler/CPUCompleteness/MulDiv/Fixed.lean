module
public import Proven.Compiler.CPUCompleteness.MulDiv.Tables
public import Proven.Compiler.CPUCompleteness.MulDiv.Views
public import Proven.Compiler.CPUCompleteness.MulDiv.Roles

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem fixed_member15 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields15 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view15]
  have small := Word.ofBitVec_bound args.right
  have bound : (dword args).lo+(dword args).hi < 131072 := by change _ < 65536 ∧ _ < 65536 at small; dsimp only [dword]; omega
  have zero : (dword args).lo+(dword args).hi = 0 ↔ args.right.toNat = 0 := by
    have value := Word.ofBitVec_value args.right
    dsimp only [dword,Word.value,limbBase] at *
    omega
  change ∃ index, [((dword args).lo : F)+((dword args).hi : F),if args.right.toNat = 0 then 1 else 0,0,0,0,0,0,0,1] =
    NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index
  simpa only [Nat.cast_add,zero] using zero_member initial program ((dword args).lo+(dword args).hi) bound

theorem fixed_member16 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields16 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view16]
  exact byte_member initial program (dword args).lo (Word.ofBitVec_bound _).1

theorem fixed_member17 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields17 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view17]
  exact byte_member initial program (dword args).hi (Word.ofBitVec_bound _).2

theorem fixed_member18 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields18 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view18]
  exact carry_member initial program (carries mode args 0) (carries_bound mode args 0)

theorem fixed_member19 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields19 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view19]
  exact carry_member initial program (carries mode args 1) (carries_bound mode args 1)

theorem fixed_member20 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields20 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view20]
  exact carry_member initial program (carries mode args 2) (carries_bound mode args 2)

theorem fixed_member23 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields23 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view23,role49]
  exact byte_member initial program (qword mode args).lo (qword_bound mode args).1

theorem fixed_member24 (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ index, CPUWitnesses.MulDiv.sourceFields24 (assignment mode s args) = NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index := by
  rw [fixed_view24,role50]
  exact byte_member initial program (qword mode args).hi (qword_bound mode args).2

end Airbender.Compiler.CPUCompleteness.MulDiv
