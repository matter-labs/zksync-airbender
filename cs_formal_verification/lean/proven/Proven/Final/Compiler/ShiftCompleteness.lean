module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.Shift.Witness

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness
set_option warningAsError true

theorem shiftBinop_complete : ShiftBinopCompletenessClaim := Shift.complete
theorem shiftBinop_complete_satisfiable : ShiftBinopCompletenessSatisfiableClaim := Shift.Witness.satisfiable

end Airbender.Compiler.CPUCompleteness
