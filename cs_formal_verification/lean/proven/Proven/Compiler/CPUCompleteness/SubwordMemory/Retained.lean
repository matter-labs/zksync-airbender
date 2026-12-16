module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Model

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def definedColumns : List Nat := [37,38,39,42,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]

theorem materialize_unchanged (w : Nat → F) (i : Nat) (bound : i < 68) (retained : i ∉ definedColumns) :
    materialize w i = w i := by
  interval_cases i
  all_goals norm_num [definedColumns] at retained
  all_goals rfl

theorem assignment_primary (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (output : BitVec 32) (i : Nat) (bound : i < 68) (retained : i ∉ definedColumns) :
    assignment mode s args output i = primary mode s args output i :=
  materialize_unchanged _ i bound retained

end Airbender.Compiler.CPUCompleteness.SubwordMemory
