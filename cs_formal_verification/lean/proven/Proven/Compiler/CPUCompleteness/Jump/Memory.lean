module
public import Proven.Compiler.CPUCompleteness.Jump.Views
public import Proven.Compiler.CPUCompleteness.Common.RegisterPorts

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem project_direct (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (i : Nat) (notFirst : i ≠ 47) (notSecond : i ≠ 48) :
    project mode logical i = logical ((indices[i]?).getD 0) := by
  unfold project targetSymbol
  rw [ite_eq_right notFirst,ite_eq_right notSecond]
  exact compatible _

theorem projected_steps (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (second : logical 38 = logical 6) (third : logical 44 = logical 7) :
    (Airbender.JumpBranchSlt.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken (project mode logical) port,
        writeToken Airbender.JumpBranchSlt.importedConstraintsTraceColumns (project mode logical) port)) =
      Construction.RegisterPorts.steps logical := by
  simp [Airbender.JumpBranchSlt.importedConstraintsMemoryPorts,Airbender.JumpBranchSlt.importedConstraintsTraceColumns,
    readToken,writeToken,MemoryAddress.code,MemoryPort.readCode,MemoryPort.writeCode,WordColumns.code,
    WordColumns.evaluate,pairCode,rawPair,Construction.RegisterPorts.steps,Construction.RegisterPorts.address,
    Construction.RegisterPorts.wordCode,project_direct mode logical compatible,indices,second,third]

theorem memory_projection (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (setup : Table F (fields 10))
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup)) :
    (⟨.jumpBranchSlt,project mode logical⟩ : Row babyBearModulus PooledFamily).memorySteps =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).memorySteps := by
  have notLoad : logical 28 = 0 := by
    simpa [symbol,Expression.eval,Verification.environment] using (compatible 28).symm
  have notStore : logical 29 = 0 := by
    simpa [symbol,Expression.eval,Verification.environment] using (compatible 29).symm
  obtain ⟨second,secondHi,third,thirdHi⟩ := Common.register_aliases setup logical core notLoad notStore
  change (Airbender.JumpBranchSlt.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken (project mode logical) port,
      writeToken Airbender.JumpBranchSlt.importedConstraintsTraceColumns (project mode logical) port))) =
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken logical port,writeToken UnifiedReduced.importedConstraintsTraceColumns logical port)))
  rw [Construction.RegisterPorts.imported_steps logical notLoad notStore secondHi thirdHi]
  exact projected_steps mode logical compatible second third

theorem boundary_projection (mode : Mode) (logical : Nat → F) :
    (⟨.jumpBranchSlt,project mode logical⟩ : Row babyBearModulus PooledFamily).start =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).start ∧
    (⟨.jumpBranchSlt,project mode logical⟩ : Row babyBearModulus PooledFamily).finish =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).finish := by cases mode <;> exact ⟨rfl,rfl⟩

end Airbender.Compiler.CPUCompleteness.Jump
