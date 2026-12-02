module
public import Human.Compiler.InitsTeardownsCompleteness
public import Proven.Compiler.StandaloneCompleteness.Complete

@[expose] public section
namespace Airbender.InitsTeardowns.Native.Completeness
set_option warningAsError true

theorem completeness : CompletenessClaim := complete
theorem completeness_satisfiable : CompletenessSatisfiableClaim := nonvacuous

end Airbender.InitsTeardowns.Native.Completeness
