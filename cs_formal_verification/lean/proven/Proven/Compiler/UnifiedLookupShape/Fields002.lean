module
public import Proven.Compiler.UnifiedLookupShape.Data

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem source_fields18 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨18,by decide⟩ = (sourceEntry setup ⟨18,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields11 logical = _
  norm_num [sourceFields11, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields19 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨19,by decide⟩ = (sourceEntry setup ⟨19,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields12 logical = _
  norm_num [sourceFields12, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields20 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨20,by decide⟩ = (sourceEntry setup ⟨20,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields13 logical = _
  norm_num [sourceFields13, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields21 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨21,by decide⟩ = (sourceEntry setup ⟨21,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields14 logical = _
  norm_num [sourceFields14, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields22 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨22,by decide⟩ = (sourceEntry setup ⟨22,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields15 logical = _
  norm_num [sourceFields15, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields23 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨23,by decide⟩ = (sourceEntry setup ⟨23,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields16 logical = _
  norm_num [sourceFields16, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields24 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨24,by decide⟩ = (sourceEntry setup ⟨24,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields17 logical = _
  norm_num [sourceFields17, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields25 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨25,by decide⟩ = (sourceEntry setup ⟨25,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_right (by decide)]
  simp only [Nat.reduceSub]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields21 logical = _
  norm_num [sourceFields21, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

end Airbender.Compiler.CPUWitnesses.Unified.Completeness
