module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Retained
public import Human.Compiler.CPUCompleteness
public import Proven.Trace.Construction.CellTokens

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The native row's memory coordinates in the common three-cell view. -/
def unpack (w : Nat → F) (i : Nat) : F :=
  if i = 28 then 1-w 10 else if i = 29 then w 10 else
  if 30 ≤ i ∧ i < 52 then w (i-17) else w i

theorem memory_unpacked (w : Nat → F) :
    (⟨.subwordMemory,w⟩ : Row babyBearModulus PooledFamily).memorySteps =
      Construction.CellPorts.steps (unpack w) := by
  change (Airbender.SubwordMemory.importedConstraintsMemoryPorts.toList.map fun port =>
    (readToken w port,writeToken Airbender.SubwordMemory.importedConstraintsTraceColumns w port)) = _
  simp [Airbender.SubwordMemory.importedConstraintsMemoryPorts,
    Airbender.SubwordMemory.importedConstraintsTraceColumns,readToken,writeToken,
    MemoryAddress.code,MemoryPort.readCode,MemoryPort.writeCode,WordColumns.code,WordColumns.evaluate,
    pairCode,rawPair,Construction.CellPorts.steps,Construction.CellPorts.wordCode,
    Construction.CellPorts.address,Construction.RegisterPorts.wordCode,Construction.RegisterPorts.address,unpack]

theorem unpack_primary (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (i : Nat) (inside : i ∈ Construction.CellView.columns) :
    unpack (assignment mode s args output) i = unpack (primary mode s args output) i := by
  have checked : Construction.CellView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i inside)
  interval_cases i
  all_goals norm_num [Construction.CellView.columns,Construction.RegisterView.columns] at inside
  all_goals simp only [unpack]
  all_goals norm_num only [Nat.reduceLeDiff,Nat.reduceLT,Nat.reduceSub,ite_true,ite_false,and_self,true_and,false_and,and_false,↓reduceIte]
  all_goals first
    | exact assignment_primary mode s args output _ (by decide) (by decide)
    | exact congrArg (fun x : F => 1-x) (assignment_primary mode s args output 10 (by decide) (by decide))

end Airbender.Compiler.CPUCompleteness.SubwordMemory
