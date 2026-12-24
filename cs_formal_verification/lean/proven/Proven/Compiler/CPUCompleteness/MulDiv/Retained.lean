module
public import Proven.Compiler.CPUCompleteness.MulDiv.Model

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def definedColumns : List Nat := List.range' 44 21

theorem materialize_unchanged (w : Nat → F) (i : Nat) (bound : i < 71) (retained : i ∉ definedColumns) :
    materialize w i = w i := by
  interval_cases i
  all_goals norm_num [definedColumns] at retained
  all_goals rfl

theorem assignment_primary (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (i : Nat) (bound : i < 71) (retained : i ∉ definedColumns) :
    assignment mode s args i = primary mode s args i := materialize_unchanged _ i bound retained

end Airbender.Compiler.CPUCompleteness.MulDiv
