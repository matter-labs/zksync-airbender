module
public import Proven.Compiler.CPUCompleteness.Shift.Coverage

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open Trace NativeArithmetic
set_option warningAsError true

theorem complete : ShiftBinopCompletenessClaim := by
  intro instruction selected before after time history premises
  rcases selected_forms instruction selected with ordinary | immediate | shifted
  · obtain ⟨mode,rd,rs1,rs2,nonzero,rfl⟩ := ordinary
    exact binary_complete mode rd rs1 rs2 nonzero before after time history premises
  · obtain ⟨mode,rd,rs1,value,nonzero,rfl⟩ := immediate
    exact immediate_complete mode rd rs1 value nonzero before after time history premises
  · obtain ⟨mode,rd,rs1,rs2,value,nonzero,rfl⟩ := shifted
    exact shiftArchitecture_complete mode rd rs1 rs2 value nonzero before after time history premises

end Airbender.Compiler.CPUCompleteness.Shift
