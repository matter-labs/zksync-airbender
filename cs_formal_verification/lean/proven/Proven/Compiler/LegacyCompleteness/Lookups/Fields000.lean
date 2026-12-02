module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries000

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields0 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand0.input.fields physical = sourceFields0 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p0 : physical (.BaseLayerMemory 88) = logical 0 :=
    placed agreement (position := 0) (by kernel_rfl)
  simp only [operand0, NativeLookups.Input.fields, sourceFields0]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p0]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement0 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup0).Contains (Verification.environment logical) ↔
      ∃ index, operand0.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields0 physical logical agreement]
  exact source_semantics0 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields1 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand1.input.fields physical = sourceFields1 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p222 : physical (.BaseLayerMemory 0) = logical 222 :=
    placed agreement (position := 222) (by kernel_rfl)
  have p224 : physical (.BaseLayerWitness 159) = logical 224 :=
    placed agreement (position := 224) (by kernel_rfl)
  simp only [operand1, NativeLookups.Input.fields, sourceFields1]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p222, p224]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement1 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup1).Contains (Verification.environment logical) ↔
      ∃ index, operand1.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields1 physical logical agreement]
  exact source_semantics1 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields2 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand2.input.fields physical = sourceFields2 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p223 : physical (.BaseLayerMemory 1) = logical 223 :=
    placed agreement (position := 223) (by kernel_rfl)
  have p224 : physical (.BaseLayerWitness 159) = logical 224 :=
    placed agreement (position := 224) (by kernel_rfl)
  simp only [operand2, NativeLookups.Input.fields, sourceFields2]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p223, p224]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement2 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup2).Contains (Verification.environment logical) ↔
      ∃ index, operand2.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields2 physical logical agreement]
  exact source_semantics2 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields3 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand3.input.fields physical = sourceFields3 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p225 : physical (.BaseLayerMemory 6) = logical 225 :=
    placed agreement (position := 225) (by kernel_rfl)
  have p227 : physical (.BaseLayerWitness 160) = logical 227 :=
    placed agreement (position := 227) (by kernel_rfl)
  simp only [operand3, NativeLookups.Input.fields, sourceFields3]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p225, p227]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement3 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup3).Contains (Verification.environment logical) ↔
      ∃ index, operand3.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields3 physical logical agreement]
  exact source_semantics3 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields4 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand4.input.fields physical = sourceFields4 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p226 : physical (.BaseLayerMemory 7) = logical 226 :=
    placed agreement (position := 226) (by kernel_rfl)
  have p227 : physical (.BaseLayerWitness 160) = logical 227 :=
    placed agreement (position := 227) (by kernel_rfl)
  simp only [operand4, NativeLookups.Input.fields, sourceFields4]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p226, p227]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement4 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup4).Contains (Verification.environment logical) ↔
      ∃ index, operand4.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields4 physical logical agreement]
  exact source_semantics4 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields5 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand5.input.fields physical = sourceFields5 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p228 : physical (.BaseLayerMemory 10) = logical 228 :=
    placed agreement (position := 228) (by kernel_rfl)
  have p230 : physical (.BaseLayerWitness 161) = logical 230 :=
    placed agreement (position := 230) (by kernel_rfl)
  simp only [operand5, NativeLookups.Input.fields, sourceFields5]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p228, p230]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement5 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup5).Contains (Verification.environment logical) ↔
      ∃ index, operand5.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields5 physical logical agreement]
  exact source_semantics5 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields6 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand6.input.fields physical = sourceFields6 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p229 : physical (.BaseLayerMemory 11) = logical 229 :=
    placed agreement (position := 229) (by kernel_rfl)
  have p230 : physical (.BaseLayerWitness 161) = logical 230 :=
    placed agreement (position := 230) (by kernel_rfl)
  simp only [operand6, NativeLookups.Input.fields, sourceFields6]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p229, p230]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement6 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup6).Contains (Verification.environment logical) ↔
      ∃ index, operand6.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields6 physical logical agreement]
  exact source_semantics6 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields7 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand7.input.fields physical = sourceFields7 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p231 : physical (.BaseLayerMemory 17) = logical 231 :=
    placed agreement (position := 231) (by kernel_rfl)
  have p233 : physical (.BaseLayerWitness 162) = logical 233 :=
    placed agreement (position := 233) (by kernel_rfl)
  simp only [operand7, NativeLookups.Input.fields, sourceFields7]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p231, p233]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement7 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup7).Contains (Verification.environment logical) ↔
      ∃ index, operand7.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields7 physical logical agreement]
  exact source_semantics7 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
