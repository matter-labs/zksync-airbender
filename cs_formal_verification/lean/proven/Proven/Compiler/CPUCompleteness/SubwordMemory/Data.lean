module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.ROM
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Store

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true

theorem data_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (conditions : Conditions mode args) :
    ∃ index, CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index := by
  cases store : mode.store
  · rcases rom_bit args with ram | rom
    · exact ram_member initial program mode s args conditions store ram
    · exact rom_member initial program mode s args conditions store rom
  · exact store_member initial program mode s args conditions store

end Airbender.Compiler.CPUCompleteness.SubwordMemory
