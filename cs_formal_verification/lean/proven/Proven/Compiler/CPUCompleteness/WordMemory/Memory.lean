module
public import Proven.Compiler.CPUCompleteness.WordMemory.Views
public import Proven.Trace.Construction.CellPorts

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem memory_projection (logical : Nat → F) (partition : logical 28 = 1-logical 29) :
    (⟨.wordMemory,project logical⟩ : Row babyBearModulus PooledFamily).memorySteps =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).memorySteps := by
  change (Airbender.WordMemory.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken (project logical) port,writeToken Airbender.WordMemory.importedConstraintsTraceColumns (project logical) port))) =
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken logical port,writeToken UnifiedReduced.importedConstraintsTraceColumns logical port)))
  simp [Airbender.WordMemory.importedConstraintsMemoryPorts,Airbender.WordMemory.importedConstraintsTraceColumns,
    UnifiedReduced.importedConstraintsMemoryPorts,UnifiedReduced.importedConstraintsTraceColumns,
    readToken,writeToken,MemoryAddress.code,MemoryPort.readCode,MemoryPort.writeCode,WordColumns.code,
    WordColumns.evaluate,pairCode,rawPair,project,targetSymbol,indices,symbol,Expression.eval,Verification.environment,partition]

theorem boundary_projection (logical : Nat → F) :
    (⟨.wordMemory,project logical⟩ : Row babyBearModulus PooledFamily).start =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).start ∧
    (⟨.wordMemory,project logical⟩ : Row babyBearModulus PooledFamily).finish =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).finish := ⟨rfl,rfl⟩

end Airbender.Compiler.CPUCompleteness.WordMemory
