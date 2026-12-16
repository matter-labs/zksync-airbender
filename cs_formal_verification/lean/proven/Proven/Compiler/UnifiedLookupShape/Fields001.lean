module
public import Proven.Compiler.UnifiedLookupShape.Data

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem source_fields9 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨9,by decide⟩ = (sourceEntry setup ⟨9,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields9 logical = _
  norm_num [sourceFields9, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields10 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨10,by decide⟩ = (sourceEntry setup ⟨10,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields20 logical = _
  norm_num [sourceFields20, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields11 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨11,by decide⟩ = (sourceEntry setup ⟨11,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields10 logical = _
  norm_num [sourceFields10, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields12 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨12,by decide⟩ = (sourceEntry setup ⟨12,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields19 logical = _
  norm_num [sourceFields19, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields13 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨13,by decide⟩ = (sourceEntry setup ⟨13,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  change sourceFields22 logical = _
  norm_num [sourceFields22, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields14 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨14,by decide⟩ = (sourceEntry setup ⟨14,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  change sourceFields23 logical = _
  norm_num [sourceFields23, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields15 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨15,by decide⟩ = (sourceEntry setup ⟨15,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  change sourceFields24 logical = _
  norm_num [sourceFields24, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields16 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨16,by decide⟩ = (sourceEntry setup ⟨16,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  change sourceFields25 logical = _
  norm_num [sourceFields25, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields17 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨17,by decide⟩ = (sourceEntry setup ⟨17,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  change sourceFields26 logical = _
  norm_num [sourceFields26, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

end Airbender.Compiler.CPUWitnesses.Unified.Completeness
