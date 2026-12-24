module
public import Proven.Compiler.UnifiedLookupShape.Data

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem source_fields0 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨0,by decide⟩ = (sourceEntry setup ⟨0,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields0 logical = _
  norm_num [sourceFields0, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields1 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨1,by decide⟩ = (sourceEntry setup ⟨1,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields1 logical = _
  norm_num [sourceFields1, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields2 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨2,by decide⟩ = (sourceEntry setup ⟨2,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields2 logical = _
  norm_num [sourceFields2, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields3 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨3,by decide⟩ = (sourceEntry setup ⟨3,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields3 logical = _
  norm_num [sourceFields3, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields4 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨4,by decide⟩ = (sourceEntry setup ⟨4,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields4 logical = _
  norm_num [sourceFields4, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields5 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨5,by decide⟩ = (sourceEntry setup ⟨5,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields5 logical = _
  norm_num [sourceFields5, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields6 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨6,by decide⟩ = (sourceEntry setup ⟨6,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields6 logical = _
  norm_num [sourceFields6, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields7 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨7,by decide⟩ = (sourceEntry setup ⟨7,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields7 logical = _
  norm_num [sourceFields7, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

theorem source_fields8 (setup : Table F (Airbender.fields 10)) (logical : Nat → F) :
    sourceTuple logical ⟨8,by decide⟩ = (sourceEntry setup ⟨8,by decide⟩).toList.map
      (fun e => e.eval (Verification.environment logical)) := by
  unfold sourceEntry
  rw [dite_eq_left (by decide)]
  op_index
  dsimp only [Verification.range16, Trace.timestampLookup]
  change sourceFields8 logical = _
  norm_num [sourceFields8, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, CircuitField.canonical, CircuitField.signedScalar,
    CircuitField.babyBear, babyBear_inverse]

end Airbender.Compiler.CPUWitnesses.Unified.Completeness
