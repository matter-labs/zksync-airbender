module
public import Human.Compiler.LegacyCompleteness
public import Proven.Compiler.LegacyCompleteness.Complete

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
set_option warningAsError true

theorem completeness : CompletenessClaim := complete
theorem completeness_satisfiable : CompletenessSatisfiableClaim := nonvacuous

end Airbender.Compiler.LegacyCompleteness
