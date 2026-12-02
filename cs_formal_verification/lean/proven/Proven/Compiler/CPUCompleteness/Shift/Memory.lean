module
public import Proven.Compiler.CPUCompleteness.Shift.Views
public import Proven.Compiler.CPUCompleteness.Common.RegisterPorts

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def portIndices : List Nat := [0,1,2,3,5,6,7,13,14,15,16,17,18,23,24,29,30,31,32,33,34,92,93,94,95,96,97]

theorem project_port (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (i : Nat) (inside : i ∈ portIndices) : project mode logical i = logical ((indices[i]?).getD 0) := by
  simp only [portIndices,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases mode
  all_goals norm_num [project,targetSymbol,indices]
  all_goals exact compatible _

private theorem byte_pair (a b : F) : a+256*((-7864320)*(b-a)) = b := by
  have inverse : (256 : F)*(-7864320) = 1 := by decide +kernel
  linear_combination (b-a)*inverse

theorem firstLow (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical) :
    project mode logical 19+256*project mode logical 20 = logical 36 := by
  change (symbol mode 74).eval (Verification.environment logical)+
    256*((-7864320)*((symbol mode 36).eval (Verification.environment logical)+
      (-1)*(symbol mode 74).eval (Verification.environment logical))) = _
  rw [compatible,compatible]
  simpa only [neg_one_mul,← sub_eq_add_neg] using byte_pair (logical 74) (logical 36)

theorem firstHigh (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical) :
    project mode logical 21+256*project mode logical 22 = logical 37 := by
  change (symbol mode 75).eval (Verification.environment logical)+
    256*((-7864320)*((symbol mode 37).eval (Verification.environment logical)+
      (-1)*(symbol mode 75).eval (Verification.environment logical))) = _
  rw [compatible,compatible]
  simpa only [neg_one_mul,← sub_eq_add_neg] using byte_pair (logical 75) (logical 37)

theorem secondLow (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical) :
    project mode logical 25+256*project mode logical 26 = logical 42 := by
  change (symbol mode 76).eval (Verification.environment logical)+
    256*((-7864320)*((symbol mode 42).eval (Verification.environment logical)+
      (-1)*(symbol mode 76).eval (Verification.environment logical))) = _
  rw [compatible,compatible]
  simpa only [neg_one_mul,← sub_eq_add_neg] using byte_pair (logical 76) (logical 42)

theorem secondHigh (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical) :
    project mode logical 27+256*project mode logical 28 = logical 43 := by
  change (symbol mode 77).eval (Verification.environment logical)+
    256*((-7864320)*((symbol mode 43).eval (Verification.environment logical)+
      (-1)*(symbol mode 77).eval (Verification.environment logical))) = _
  rw [compatible,compatible]
  simpa only [neg_one_mul,← sub_eq_add_neg] using byte_pair (logical 77) (logical 43)

theorem projected_steps (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (second : logical 38 = logical 6) (third : logical 44 = logical 7) :
    (Airbender.ShiftBinop.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken (project mode logical) port,
        writeToken Airbender.ShiftBinop.importedConstraintsTraceColumns (project mode logical) port)) =
      Construction.RegisterPorts.steps logical := by
  simp [Airbender.ShiftBinop.importedConstraintsMemoryPorts,Airbender.ShiftBinop.importedConstraintsTraceColumns,
    readToken,writeToken,MemoryAddress.code,MemoryPort.readCode,MemoryPort.writeCode,WordColumns.code,
    WordColumns.evaluate,pairCode,rawPair,Construction.RegisterPorts.steps,Construction.RegisterPorts.address,
    Construction.RegisterPorts.wordCode,firstLow mode logical compatible,firstHigh mode logical compatible,
    secondLow mode logical compatible,secondHigh mode logical compatible,
    project_port mode logical compatible,portIndices,indices,second,third]

theorem memory_projection (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (setup : Table F (fields 10))
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup)) :
    (⟨.shiftBinop,project mode logical⟩ : Row babyBearModulus PooledFamily).memorySteps =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).memorySteps := by
  have notLoad : logical 28 = 0 := by
    simpa [symbol,Expression.eval,Verification.environment] using (compatible 28).symm
  have notStore : logical 29 = 0 := by
    simpa [symbol,Expression.eval,Verification.environment] using (compatible 29).symm
  obtain ⟨second,secondHi,third,thirdHi⟩ := Common.register_aliases setup logical core notLoad notStore
  change (Airbender.ShiftBinop.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken (project mode logical) port,
      writeToken Airbender.ShiftBinop.importedConstraintsTraceColumns (project mode logical) port))) =
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map (fun port =>
    (readToken logical port,writeToken UnifiedReduced.importedConstraintsTraceColumns logical port)))
  rw [Construction.RegisterPorts.imported_steps logical notLoad notStore secondHi thirdHi]
  exact projected_steps mode logical compatible second third

theorem boundary_projection (mode : Mode) (logical : Nat → F) :
    (⟨.shiftBinop,project mode logical⟩ : Row babyBearModulus PooledFamily).start =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).start ∧
    (⟨.shiftBinop,project mode logical⟩ : Row babyBearModulus PooledFamily).finish =
      (⟨.machine,logical⟩ : Row babyBearModulus UnifiedFamily).finish := by cases mode <;> exact ⟨rfl,rfl⟩

end Airbender.Compiler.CPUCompleteness.Shift
