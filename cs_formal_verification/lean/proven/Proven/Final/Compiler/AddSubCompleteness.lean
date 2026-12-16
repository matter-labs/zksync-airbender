module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.AddSub.Witness

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness
set_option warningAsError true

theorem addSub_arithmetic_complete : AddSubArithmeticCompletenessClaim := AddSub.arithmetic_complete
theorem addSub_arithmetic_complete_satisfiable : AddSubArithmeticCompletenessSatisfiableClaim := AddSub.Witness.arithmetic

theorem addSub_modular_complete : AddSubModularCompletenessClaim := AddSub.modular_complete
theorem addSub_modular_complete_satisfiable : AddSubModularCompletenessSatisfiableClaim := AddSub.Witness.modular

theorem addSub_input_complete : AddSubInputCompletenessClaim := AddSub.input_complete
theorem addSub_input_complete_satisfiable : AddSubInputCompletenessSatisfiableClaim := AddSub.Witness.input

theorem addSub_discard_complete : AddSubDiscardCompletenessClaim := AddSub.discard_complete
theorem addSub_discard_complete_satisfiable : AddSubDiscardCompletenessSatisfiableClaim := AddSub.Witness.discard

theorem addSub_caller_complete : AddSubCallerCompletenessClaim := AddSub.caller_complete
theorem addSub_caller_complete_satisfiable : AddSubCallerCompletenessSatisfiableClaim := AddSub.Witness.caller

end Airbender.Compiler.CPUCompleteness
