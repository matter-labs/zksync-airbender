module
public import Proven.Compiler.CPUCompleteness.Shift.Native
public import Proven.Compiler.CPUWitnesses.ShiftBinop.Data
public import Proven.Compiler.CPUCompleteness.AddSub.Ranges

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def rangeVariables : Vector Nat 2 := #v[30,31]

theorem source_range16 (setup : Table F (fields 10)) (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup)) :
    ∀ i : Fin 2, (logical rangeVariables[i.val]).val < 65536 := by
  have facts := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  intro i
  fin_cases i
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 11) (by change 11 < 18; decide))
    simpa [rangeVariables,Expression.eval,Verification.environment,Arithmetic.limbBase] using Verification.range16_bound accepted
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 12) (by change 12 < 18; decide))
    simpa [rangeVariables,Expression.eval,Verification.environment,Arithmetic.limbBase] using Verification.range16_bound accepted

abbrev timestampValues := AddSub.timestampValues
abbrev source_timestamp := AddSub.source_timestamp

end Airbender.Compiler.CPUCompleteness.Shift
