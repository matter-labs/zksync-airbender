module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Matching
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Scalar

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- The architectural builder supplies the actual decoder slot; every other
    native equation and query is constructed by this module. -/
noncomputable def buildNative (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (conditions : Conditions mode args)
    (pcFits : s.pc+4 < 4294967296) (aligned : s.time%4 = 0)
    (earlier : ∀ port, s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288)
    (decoder : ∃ index, CPUWitnesses.SubwordMemory.sourceFields10
      (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index) :
    ProgramLogicalRowCertificate (NativePublicSetup.rows initial program) := by
  have extended := native_of_model (Verification.subwordTable (ROM.wordsRV initial)) mode s args
    (result mode (ROM.wordsRV initial) args) conditions
  let physical := Classical.choose extended
  have facts := Classical.choose_spec extended
  exact {
    row := ⟨.subwordMemory,assignment mode s args (result mode (ROM.wordsRV initial) args)⟩
    physical := physical
    arithmetic := facts.1
    placement := facts.2
    lookups := arguments initial program mode s args conditions pcFits aligned earlier fits physical facts.2 decoder
    active := rfl }

end Airbender.Compiler.CPUCompleteness.SubwordMemory
