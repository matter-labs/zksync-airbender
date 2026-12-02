module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Witness

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness
set_option warningAsError true

theorem subwordMemory_complete : SubwordMemoryCompletenessClaim := SubwordMemory.complete
theorem subwordMemory_complete_satisfiable : SubwordMemoryCompletenessSatisfiableClaim := SubwordMemory.Witness.satisfiable

end Airbender.Compiler.CPUCompleteness
