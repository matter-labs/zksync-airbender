module
public import Proven.Compiler.CPUCompleteness.Jump.Native
public import Proven.Compiler.CPUWitnesses.JumpBranch.Data
public import Proven.Compiler.CPUCompleteness.AddSub.Ranges

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def rangeVariables : Vector Nat 4 := #v[74,75,1,64]

theorem source_range16 (setup : Table F (fields 10)) (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup)) :
    ∀ i : Fin 4, (logical rangeVariables[i.val]).val < 65536 := by
  have facts := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  intro i
  fin_cases i
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 0) (by change 0 < 18; decide))
    simpa [rangeVariables,Expression.eval,Verification.environment,Arithmetic.limbBase] using Verification.range16_bound accepted
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 1) (by change 1 < 18; decide))
    simpa [rangeVariables,Expression.eval,Verification.environment,Arithmetic.limbBase] using Verification.range16_bound accepted
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 4) (by change 4 < 18; decide))
    simpa [rangeVariables,Expression.eval,Verification.environment,Arithmetic.limbBase] using Verification.range16_bound accepted
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 5) (by change 5 < 18; decide))
    simpa [rangeVariables,Expression.eval,Verification.environment,Arithmetic.limbBase] using Verification.range16_bound accepted

abbrev timestampValues := AddSub.timestampValues
abbrev source_timestamp := AddSub.source_timestamp

end Airbender.Compiler.CPUCompleteness.Jump
