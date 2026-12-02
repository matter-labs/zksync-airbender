module
public import Proven.Compiler.CPUCompleteness.Common.PublicTables
public import Proven.Trace.Machine.Selectors
public import Proven.Trace.Construction.RegisterPorts

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Common
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem register_aliases (setup : Table F (fields 10)) (logical : Nat → F)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (notLoad : logical 28 = 0) (notStore : logical 29 = 0) :
    logical 38 = logical 6 ∧ logical 39 = 0 ∧ logical 44 = logical 7 ∧ logical 45 = 0 := by
  have first := Verification.assertion_of_holds core ⟨26,by change 26 < 120; decide⟩
  have second := Verification.assertion_of_holds core ⟨27,by change 27 < 120; decide⟩
  have third := Verification.assertion_of_holds core ⟨28,by change 28 < 120; decide⟩
  have fourth := Verification.assertion_of_holds core ⟨29,by change 29 < 120; decide⟩
  op_index at first second third fourth
  simp [Expression.eval,Verification.environment,notLoad,notStore] at first second third fourth
  exact ⟨by linear_combination first,by linear_combination second,
    by linear_combination third,by linear_combination fourth⟩

end Airbender.Compiler.CPUCompleteness.Common
