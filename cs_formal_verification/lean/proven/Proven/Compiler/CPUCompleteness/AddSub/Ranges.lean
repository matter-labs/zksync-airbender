module
public import Proven.Compiler.CPUCompleteness.AddSub.Native
public import Proven.Compiler.CPUWitnesses.AddSub.Data
public import Proven.Trace.Timestamps

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def rangeVariables : Vector Nat 6 := #v[74,75,50,51,30,31]

theorem source_range16 (setup : Table F (fields 10)) (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraints setup)) :
    ∀ i : Fin 6, (logical rangeVariables[i.val]).val < 65536 := by
  have facts := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  intro i
  fin_cases i
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 0) (by change 0 < 18; decide))
    have bounded := Verification.range16_bound accepted
    simpa [rangeVariables,Airbender.Expression.eval,Verification.environment,Arithmetic.limbBase] using bounded
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 1) (by change 1 < 18; decide))
    have bounded := Verification.range16_bound accepted
    simpa [rangeVariables,Airbender.Expression.eval,Verification.environment,Arithmetic.limbBase] using bounded
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 2) (by change 2 < 18; decide))
    have bounded := Verification.range16_bound accepted
    simpa [rangeVariables,Airbender.Expression.eval,Verification.environment,Arithmetic.limbBase] using bounded
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 3) (by change 3 < 18; decide))
    have bounded := Verification.range16_bound accepted
    simpa [rangeVariables,Airbender.Expression.eval,Verification.environment,Arithmetic.limbBase] using bounded
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 11) (by change 11 < 18; decide))
    have bounded := Verification.range16_bound accepted
    simpa [rangeVariables,Airbender.Expression.eval,Verification.environment,Arithmetic.limbBase] using bounded
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraints setup)) (n := 12) (by change 12 < 18; decide))
    have bounded := Verification.range16_bound accepted
    simpa [rangeVariables,Airbender.Expression.eval,Verification.environment,Arithmetic.limbBase] using bounded


def timestampValues (logical : Nat → F) : Vector F 8 :=
  #v[logical 32,logical 33,
    -logical 2+logical 34+524288*logical 123,
    -logical 3+logical 35-logical 123+524288,
    -logical 2+logical 40+524288*logical 124-1,
    -logical 3+logical 41-logical 124+524288,
    -logical 2+logical 46+524288*logical 125-2,
    -logical 3+logical 47-logical 125+524288]

theorem bound_of_eq (left right : F) (bound : right.val < 524288) (same : left = right) : left.val < 524288 :=
  same ▸ bound

theorem source_timestamp (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) :
    ∀ i : Fin 8, (timestampValues logical)[i.val].val < 524288 := by
  have facts := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp holds).2
  intro i
  fin_cases i
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 0) (by change 0 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change logical 32 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 1) (by change 1 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change logical 33 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 2) (by change 2 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change -logical 2+logical 34+524288*logical 123 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 3) (by change 3 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change -logical 3+logical 35-logical 123+524288 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 4) (by change 4 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change -logical 2+logical 40+524288*logical 124-1 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 5) (by change 5 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change -logical 3+logical 41-logical 124+524288 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 6) (by change 6 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change -logical 2+logical 46+524288*logical 125-2 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring
  · have accepted := facts _ (List.getElem_mem
      (l := FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))) (n := 7) (by change 7 < 8; decide))
    have bounded := Trace.Proofs.range_bound accepted
    apply bound_of_eq _ _ bounded
    change -logical 3+logical 47-logical 125+524288 = _
    simp only [Airbender.Expression.eval,Verification.environment]
    norm_num only [Int.cast_ofNat,Int.cast_negSucc]; ring

end Airbender.Compiler.CPUCompleteness.AddSub
