module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries000
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries001

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields8 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand8.input.fields physical = sourceFields8 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p232 : physical (.BaseLayerMemory 18) = logical 232 :=
    placed agreement (position := 232) (by kernel_rfl)
  have p233 : physical (.BaseLayerWitness 162) = logical 233 :=
    placed agreement (position := 233) (by kernel_rfl)
  simp only [operand8, NativeLookups.Input.fields, sourceFields8]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p232, p233]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement8 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup8).Contains (Verification.environment logical) ↔
      ∃ index, operand8.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields8 physical logical agreement]
  exact source_semantics8 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields9 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand9.input.fields physical = sourceFields9 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p234 : physical (.BaseLayerMemory 23) = logical 234 :=
    placed agreement (position := 234) (by kernel_rfl)
  have p236 : physical (.BaseLayerWitness 163) = logical 236 :=
    placed agreement (position := 236) (by kernel_rfl)
  simp only [operand9, NativeLookups.Input.fields, sourceFields9]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p234, p236]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement9 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup9).Contains (Verification.environment logical) ↔
      ∃ index, operand9.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields9 physical logical agreement]
  exact source_semantics9 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields10 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand10.input.fields physical = sourceFields10 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p235 : physical (.BaseLayerMemory 24) = logical 235 :=
    placed agreement (position := 235) (by kernel_rfl)
  have p236 : physical (.BaseLayerWitness 163) = logical 236 :=
    placed agreement (position := 236) (by kernel_rfl)
  simp only [operand10, NativeLookups.Input.fields, sourceFields10]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p235, p236]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement10 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup10).Contains (Verification.environment logical) ↔
      ∃ index, operand10.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields10 physical logical agreement]
  exact source_semantics10 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields11 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand11.input.fields physical = sourceFields11 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p237 : physical (.BaseLayerMemory 30) = logical 237 :=
    placed agreement (position := 237) (by kernel_rfl)
  have p239 : physical (.BaseLayerWitness 164) = logical 239 :=
    placed agreement (position := 239) (by kernel_rfl)
  simp only [operand11, NativeLookups.Input.fields, sourceFields11]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p237, p239]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement11 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup11).Contains (Verification.environment logical) ↔
      ∃ index, operand11.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields11 physical logical agreement]
  exact source_semantics11 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields12 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand12.input.fields physical = sourceFields12 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p238 : physical (.BaseLayerMemory 31) = logical 238 :=
    placed agreement (position := 238) (by kernel_rfl)
  have p239 : physical (.BaseLayerWitness 164) = logical 239 :=
    placed agreement (position := 239) (by kernel_rfl)
  simp only [operand12, NativeLookups.Input.fields, sourceFields12]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p238, p239]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement12 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup12).Contains (Verification.environment logical) ↔
      ∃ index, operand12.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields12 physical logical agreement]
  exact source_semantics12 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields13 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand13.input.fields physical = sourceFields13 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p240 : physical (.BaseLayerMemory 36) = logical 240 :=
    placed agreement (position := 240) (by kernel_rfl)
  have p242 : physical (.BaseLayerWitness 165) = logical 242 :=
    placed agreement (position := 242) (by kernel_rfl)
  simp only [operand13, NativeLookups.Input.fields, sourceFields13]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p240, p242]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement13 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup13).Contains (Verification.environment logical) ↔
      ∃ index, operand13.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields13 physical logical agreement]
  exact source_semantics13 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields14 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand14.input.fields physical = sourceFields14 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p241 : physical (.BaseLayerMemory 37) = logical 241 :=
    placed agreement (position := 241) (by kernel_rfl)
  have p242 : physical (.BaseLayerWitness 165) = logical 242 :=
    placed agreement (position := 242) (by kernel_rfl)
  simp only [operand14, NativeLookups.Input.fields, sourceFields14]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p241, p242]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement14 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup14).Contains (Verification.environment logical) ↔
      ∃ index, operand14.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields14 physical logical agreement]
  exact source_semantics14 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields15 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand15.input.fields physical = sourceFields15 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p243 : physical (.BaseLayerMemory 43) = logical 243 :=
    placed agreement (position := 243) (by kernel_rfl)
  have p245 : physical (.BaseLayerWitness 166) = logical 245 :=
    placed agreement (position := 245) (by kernel_rfl)
  simp only [operand15, NativeLookups.Input.fields, sourceFields15]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p243, p245]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement15 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup15).Contains (Verification.environment logical) ↔
      ∃ index, operand15.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields15 physical logical agreement]
  exact source_semantics15 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
