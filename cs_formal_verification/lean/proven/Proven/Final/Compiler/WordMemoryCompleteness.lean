module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.WordMemory.Witness

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness
set_option warningAsError true

theorem wordMemory_load_complete : WordLoadCompletenessClaim := WordMemory.load_complete
theorem wordMemory_store_complete : WordStoreCompletenessClaim := WordMemory.store_complete
theorem wordMemory_load_complete_satisfiable : WordLoadCompletenessSatisfiableClaim := WordMemory.Witness.load
theorem wordMemory_store_complete_satisfiable : WordStoreCompletenessSatisfiableClaim := WordMemory.Witness.store

end Airbender.Compiler.CPUCompleteness
