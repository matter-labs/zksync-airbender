module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries001

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields16 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand16.input.fields physical = sourceFields16 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p244 : physical (.BaseLayerMemory 44) = logical 244 :=
    placed agreement (position := 244) (by kernel_rfl)
  have p245 : physical (.BaseLayerWitness 166) = logical 245 :=
    placed agreement (position := 245) (by kernel_rfl)
  simp only [operand16, NativeLookups.Input.fields, sourceFields16]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p244, p245]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement16 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup16).Contains (Verification.environment logical) ↔
      ∃ index, operand16.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields16 physical logical agreement]
  exact source_semantics16 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields17 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand17.input.fields physical = sourceFields17 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p246 : physical (.BaseLayerMemory 49) = logical 246 :=
    placed agreement (position := 246) (by kernel_rfl)
  have p248 : physical (.BaseLayerWitness 167) = logical 248 :=
    placed agreement (position := 248) (by kernel_rfl)
  simp only [operand17, NativeLookups.Input.fields, sourceFields17]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p246, p248]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement17 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup17).Contains (Verification.environment logical) ↔
      ∃ index, operand17.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields17 physical logical agreement]
  exact source_semantics17 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields18 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand18.input.fields physical = sourceFields18 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p247 : physical (.BaseLayerMemory 50) = logical 247 :=
    placed agreement (position := 247) (by kernel_rfl)
  have p248 : physical (.BaseLayerWitness 167) = logical 248 :=
    placed agreement (position := 248) (by kernel_rfl)
  simp only [operand18, NativeLookups.Input.fields, sourceFields18]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p247, p248]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement18 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup18).Contains (Verification.environment logical) ↔
      ∃ index, operand18.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields18 physical logical agreement]
  exact source_semantics18 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields19 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand19.input.fields physical = sourceFields19 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p249 : physical (.BaseLayerMemory 56) = logical 249 :=
    placed agreement (position := 249) (by kernel_rfl)
  have p251 : physical (.BaseLayerWitness 168) = logical 251 :=
    placed agreement (position := 251) (by kernel_rfl)
  simp only [operand19, NativeLookups.Input.fields, sourceFields19]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p249, p251]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement19 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup19).Contains (Verification.environment logical) ↔
      ∃ index, operand19.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields19 physical logical agreement]
  exact source_semantics19 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields20 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand20.input.fields physical = sourceFields20 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p250 : physical (.BaseLayerMemory 57) = logical 250 :=
    placed agreement (position := 250) (by kernel_rfl)
  have p251 : physical (.BaseLayerWitness 168) = logical 251 :=
    placed agreement (position := 251) (by kernel_rfl)
  simp only [operand20, NativeLookups.Input.fields, sourceFields20]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p250, p251]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement20 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup20).Contains (Verification.environment logical) ↔
      ∃ index, operand20.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields20 physical logical agreement]
  exact source_semantics20 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields21 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand21.input.fields physical = sourceFields21 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p252 : physical (.BaseLayerMemory 62) = logical 252 :=
    placed agreement (position := 252) (by kernel_rfl)
  have p254 : physical (.BaseLayerWitness 169) = logical 254 :=
    placed agreement (position := 254) (by kernel_rfl)
  simp only [operand21, NativeLookups.Input.fields, sourceFields21]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p252, p254]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement21 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup21).Contains (Verification.environment logical) ↔
      ∃ index, operand21.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields21 physical logical agreement]
  exact source_semantics21 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields22 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand22.input.fields physical = sourceFields22 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p253 : physical (.BaseLayerMemory 63) = logical 253 :=
    placed agreement (position := 253) (by kernel_rfl)
  have p254 : physical (.BaseLayerWitness 169) = logical 254 :=
    placed agreement (position := 254) (by kernel_rfl)
  simp only [operand22, NativeLookups.Input.fields, sourceFields22]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p253, p254]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement22 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup22).Contains (Verification.environment logical) ↔
      ∃ index, operand22.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields22 physical logical agreement]
  exact source_semantics22 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields23 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand23.input.fields physical = sourceFields23 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p255 : physical (.BaseLayerMemory 69) = logical 255 :=
    placed agreement (position := 255) (by kernel_rfl)
  have p257 : physical (.BaseLayerWitness 170) = logical 257 :=
    placed agreement (position := 257) (by kernel_rfl)
  simp only [operand23, NativeLookups.Input.fields, sourceFields23]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p255, p257]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement23 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup23).Contains (Verification.environment logical) ↔
      ∃ index, operand23.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields23 physical logical agreement]
  exact source_semantics23 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
