module
public import Proven.Compiler.CPUCompleteness.MulDiv.Matching
public import Proven.Compiler.CPUCompleteness.MulDiv.Scalar

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable def buildNative (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (pcFits : s.pc+4 < 4294967296) (aligned : s.time%4 = 0)
    (earlier : ∀ port, s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288)
    (decoder : ∃ index, CPUWitnesses.MulDiv.sourceFields14 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index) :
    ProgramLogicalRowCertificate (NativePublicSetup.rows initial program) := by
  have extended := native_of_model mode s args
  let physical := Classical.choose extended
  have facts := Classical.choose_spec extended
  exact {
    row := ⟨.mulDiv,assignment mode s args⟩
    physical := physical
    arithmetic := facts.1
    placement := facts.2
    lookups := arguments initial program mode s args pcFits aligned earlier fits physical facts.2 decoder
    active := rfl }

end Airbender.Compiler.CPUCompleteness.MulDiv
