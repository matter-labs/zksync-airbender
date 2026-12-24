module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.MulDiv.Witness

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness
set_option warningAsError true

theorem mulDiv_complete : MulDivCompletenessClaim := MulDiv.complete
theorem mulDiv_complete_satisfiable : MulDivCompletenessSatisfiableClaim := MulDiv.Witness.satisfiable

end Airbender.Compiler.CPUCompleteness
