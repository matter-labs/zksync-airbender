module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries002

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields24 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand24.input.fields physical = sourceFields24 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p256 : physical (.BaseLayerMemory 70) = logical 256 :=
    placed agreement (position := 256) (by kernel_rfl)
  have p257 : physical (.BaseLayerWitness 170) = logical 257 :=
    placed agreement (position := 257) (by kernel_rfl)
  simp only [operand24, NativeLookups.Input.fields, sourceFields24]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p256, p257]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement24 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup24).Contains (Verification.environment logical) ↔
      ∃ index, operand24.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields24 physical logical agreement]
  exact source_semantics24 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields25 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand25.input.fields physical = sourceFields25 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p258 : physical (.BaseLayerMemory 75) = logical 258 :=
    placed agreement (position := 258) (by kernel_rfl)
  have p260 : physical (.BaseLayerWitness 171) = logical 260 :=
    placed agreement (position := 260) (by kernel_rfl)
  simp only [operand25, NativeLookups.Input.fields, sourceFields25]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p258, p260]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement25 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup25).Contains (Verification.environment logical) ↔
      ∃ index, operand25.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields25 physical logical agreement]
  exact source_semantics25 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields26 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand26.input.fields physical = sourceFields26 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p259 : physical (.BaseLayerMemory 76) = logical 259 :=
    placed agreement (position := 259) (by kernel_rfl)
  have p260 : physical (.BaseLayerWitness 171) = logical 260 :=
    placed agreement (position := 260) (by kernel_rfl)
  simp only [operand26, NativeLookups.Input.fields, sourceFields26]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p259, p260]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement26 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup26).Contains (Verification.environment logical) ↔
      ∃ index, operand26.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields26 physical logical agreement]
  exact source_semantics26 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields27 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand27.input.fields physical = sourceFields27 logical := by
  have p1 : physical (.BaseLayerMemory 89) = logical 1 :=
    placed agreement (position := 1) (by kernel_rfl)
  have p261 : physical (.BaseLayerMemory 82) = logical 261 :=
    placed agreement (position := 261) (by kernel_rfl)
  have p263 : physical (.BaseLayerWitness 172) = logical 263 :=
    placed agreement (position := 263) (by kernel_rfl)
  simp only [operand27, NativeLookups.Input.fields, sourceFields27]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p1, p261, p263]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement27 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup27).Contains (Verification.environment logical) ↔
      ∃ index, operand27.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields27 physical logical agreement]
  exact source_semantics27 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields28 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand28.input.fields physical = sourceFields28 logical := by
  have p2 : physical (.BaseLayerMemory 90) = logical 2 :=
    placed agreement (position := 2) (by kernel_rfl)
  have p262 : physical (.BaseLayerMemory 83) = logical 262 :=
    placed agreement (position := 262) (by kernel_rfl)
  have p263 : physical (.BaseLayerWitness 172) = logical 263 :=
    placed agreement (position := 263) (by kernel_rfl)
  simp only [operand28, NativeLookups.Input.fields, sourceFields28]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p2, p262, p263]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement28 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup28).Contains (Verification.environment logical) ↔
      ∃ index, operand28.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields28 physical logical agreement]
  exact source_semantics28 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields29 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand29.input.fields physical = sourceFields29 logical := by
  have p0 : physical (.BaseLayerMemory 88) = logical 0 :=
    placed agreement (position := 0) (by kernel_rfl)
  have p3 : physical (.BaseLayerMemory 2) = logical 3 :=
    placed agreement (position := 3) (by kernel_rfl)
  have p7 : physical (.BaseLayerMemory 14) = logical 7 :=
    placed agreement (position := 7) (by kernel_rfl)
  have p8 : physical (.BaseLayerMemory 27) = logical 8 :=
    placed agreement (position := 8) (by kernel_rfl)
  have p9 : physical (.BaseLayerMemory 40) = logical 9 :=
    placed agreement (position := 9) (by kernel_rfl)
  have p10 : physical (.BaseLayerMemory 53) = logical 10 :=
    placed agreement (position := 10) (by kernel_rfl)
  have p11 : physical (.BaseLayerMemory 66) = logical 11 :=
    placed agreement (position := 11) (by kernel_rfl)
  have p12 : physical (.BaseLayerMemory 79) = logical 12 :=
    placed agreement (position := 12) (by kernel_rfl)
  simp only [operand29, NativeLookups.Input.fields, sourceFields29, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p0, p3, p7, p8, p9, p10, p11, p12]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement29 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup29).Contains (Verification.environment logical) ↔
      ∃ index, operand29.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields29 physical logical agreement]
  exact source_semantics29 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields30 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand30.input.fields physical = sourceFields30 logical := by
  have p102 : physical (.BaseLayerWitness 39) = logical 102 :=
    placed agreement (position := 102) (by kernel_rfl)
  have p110 : physical (.BaseLayerWitness 47) = logical 110 :=
    placed agreement (position := 110) (by kernel_rfl)
  have p118 : physical (.BaseLayerWitness 55) = logical 118 :=
    placed agreement (position := 118) (by kernel_rfl)
  have p63 : physical (.BaseLayerWitness 0) = logical 63 :=
    placed agreement (position := 63) (by kernel_rfl)
  have p64 : physical (.BaseLayerWitness 1) = logical 64 :=
    placed agreement (position := 64) (by kernel_rfl)
  have p65 : physical (.BaseLayerWitness 2) = logical 65 :=
    placed agreement (position := 65) (by kernel_rfl)
  have p66 : physical (.BaseLayerWitness 3) = logical 66 :=
    placed agreement (position := 66) (by kernel_rfl)
  have p67 : physical (.BaseLayerWitness 4) = logical 67 :=
    placed agreement (position := 67) (by kernel_rfl)
  have p68 : physical (.BaseLayerWitness 5) = logical 68 :=
    placed agreement (position := 68) (by kernel_rfl)
  have p69 : physical (.BaseLayerWitness 6) = logical 69 :=
    placed agreement (position := 69) (by kernel_rfl)
  simp only [operand30, NativeLookups.Input.fields, sourceFields30, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p102, p110, p118, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement30 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup30).Contains (Verification.environment logical) ↔
      ∃ index, operand30.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields30 physical logical agreement]
  exact source_semantics30 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields31 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand31.input.fields physical = sourceFields31 logical := by
  have p103 : physical (.BaseLayerWitness 40) = logical 103 :=
    placed agreement (position := 103) (by kernel_rfl)
  have p111 : physical (.BaseLayerWitness 48) = logical 111 :=
    placed agreement (position := 111) (by kernel_rfl)
  have p119 : physical (.BaseLayerWitness 56) = logical 119 :=
    placed agreement (position := 119) (by kernel_rfl)
  have p63 : physical (.BaseLayerWitness 0) = logical 63 :=
    placed agreement (position := 63) (by kernel_rfl)
  have p64 : physical (.BaseLayerWitness 1) = logical 64 :=
    placed agreement (position := 64) (by kernel_rfl)
  have p65 : physical (.BaseLayerWitness 2) = logical 65 :=
    placed agreement (position := 65) (by kernel_rfl)
  have p66 : physical (.BaseLayerWitness 3) = logical 66 :=
    placed agreement (position := 66) (by kernel_rfl)
  have p67 : physical (.BaseLayerWitness 4) = logical 67 :=
    placed agreement (position := 67) (by kernel_rfl)
  have p68 : physical (.BaseLayerWitness 5) = logical 68 :=
    placed agreement (position := 68) (by kernel_rfl)
  have p69 : physical (.BaseLayerWitness 6) = logical 69 :=
    placed agreement (position := 69) (by kernel_rfl)
  simp only [operand31, NativeLookups.Input.fields, sourceFields31, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p103, p111, p119, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement31 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup31).Contains (Verification.environment logical) ↔
      ∃ index, operand31.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields31 physical logical agreement]
  exact source_semantics31 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
