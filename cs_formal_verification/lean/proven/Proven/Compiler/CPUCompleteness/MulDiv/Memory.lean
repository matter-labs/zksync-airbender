module
public import Proven.Compiler.CPUCompleteness.MulDiv.Retained
public import Human.Compiler.CPUCompleteness
public import Proven.Trace.Construction.CellTokens

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def unpack (w : Nat → F) : Nat → F
  | 28 | 29 | 39 | 45 => 0
  | 34 => w 18 | 35 => w 19 | 36 => w 20 | 37 => w 21
  | 38 => w 6 | 40 => w 22 | 41 => w 23 | 42 => w 24 | 43 => w 25
  | 44 => w 7 | 46 => w 30 | 47 => w 31 | 48 => w 26 | 49 => w 27
  | 50 => w 28 | 51 => w 29
  | i => w i

theorem memory_unpacked (w : Nat → F) :
    (⟨.mulDiv,w⟩ : Row babyBearModulus PooledFamily).memorySteps = Construction.CellPorts.steps (unpack w) := by
  change (Airbender.MulDiv.importedConstraintsMemoryPorts.toList.map fun port =>
    (readToken w port,writeToken Airbender.MulDiv.importedConstraintsTraceColumns w port)) = _
  simp [Airbender.MulDiv.importedConstraintsMemoryPorts,Airbender.MulDiv.importedConstraintsTraceColumns,
    readToken,writeToken,MemoryAddress.code,MemoryPort.readCode,MemoryPort.writeCode,WordColumns.code,
    WordColumns.evaluate,pairCode,rawPair,Construction.CellPorts.steps,Construction.CellPorts.wordCode,
    Construction.CellPorts.address,Construction.RegisterPorts.wordCode,Construction.RegisterPorts.address,unpack]

theorem unpack_primary (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (i : Nat) (inside : i ∈ Construction.CellView.columns) :
    unpack (assignment mode s args) i = unpack (primary mode s args) i := by
  have checked : Construction.CellView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i inside)
  interval_cases i
  all_goals norm_num [Construction.CellView.columns,Construction.RegisterView.columns,Construction.RegisterView.rawColumns] at inside
  all_goals rfl

end Airbender.Compiler.CPUCompleteness.MulDiv
