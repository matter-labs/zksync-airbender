module
public import Proven.Compiler.CPUCompleteness.WordMemory.Architecture

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
set_option warningAsError true

theorem load_complete : WordLoadCompletenessClaim := by
  intro rd rs1 offset nonzero before after time history premises
  exact complete false rd rs1 0 offset (fun _ => nonzero) before after time history premises

theorem store_complete : WordStoreCompletenessClaim := by
  intro rs2 rs1 offset before after time history premises
  exact complete true 0 rs1 rs2 offset (by intro impossible; cases impossible) before after time history premises

end Airbender.Compiler.CPUCompleteness.WordMemory
