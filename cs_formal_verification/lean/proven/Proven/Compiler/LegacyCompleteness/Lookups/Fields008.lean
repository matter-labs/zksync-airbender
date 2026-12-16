module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries005

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields64 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand64.input.fields physical = sourceFields64 logical := by
  have p200 : physical (.BaseLayerWitness 137) = logical 200 :=
    placed agreement (position := 200) (by kernel_rfl)
  have p208 : physical (.BaseLayerWitness 145) = logical 208 :=
    placed agreement (position := 208) (by kernel_rfl)
  have p216 : physical (.BaseLayerWitness 153) = logical 216 :=
    placed agreement (position := 216) (by kernel_rfl)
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
  simp only [operand64, NativeLookups.Input.fields, sourceFields64, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p200, p208, p216, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement64 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup64).Contains (Verification.environment logical) ↔
      ∃ index, operand64.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields64 physical logical agreement]
  exact source_semantics64 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields65 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand65.input.fields physical = sourceFields65 logical := by
  have p201 : physical (.BaseLayerWitness 138) = logical 201 :=
    placed agreement (position := 201) (by kernel_rfl)
  have p209 : physical (.BaseLayerWitness 146) = logical 209 :=
    placed agreement (position := 209) (by kernel_rfl)
  have p217 : physical (.BaseLayerWitness 154) = logical 217 :=
    placed agreement (position := 217) (by kernel_rfl)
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
  simp only [operand65, NativeLookups.Input.fields, sourceFields65, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p201, p209, p217, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement65 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup65).Contains (Verification.environment logical) ↔
      ∃ index, operand65.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields65 physical logical agreement]
  exact source_semantics65 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields66 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand66.input.fields physical = sourceFields66 logical := by
  have p202 : physical (.BaseLayerWitness 139) = logical 202 :=
    placed agreement (position := 202) (by kernel_rfl)
  have p210 : physical (.BaseLayerWitness 147) = logical 210 :=
    placed agreement (position := 210) (by kernel_rfl)
  have p218 : physical (.BaseLayerWitness 155) = logical 218 :=
    placed agreement (position := 218) (by kernel_rfl)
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
  simp only [operand66, NativeLookups.Input.fields, sourceFields66, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p202, p210, p218, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement66 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup66).Contains (Verification.environment logical) ↔
      ∃ index, operand66.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields66 physical logical agreement]
  exact source_semantics66 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields67 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand67.input.fields physical = sourceFields67 logical := by
  have p203 : physical (.BaseLayerWitness 140) = logical 203 :=
    placed agreement (position := 203) (by kernel_rfl)
  have p211 : physical (.BaseLayerWitness 148) = logical 211 :=
    placed agreement (position := 211) (by kernel_rfl)
  have p219 : physical (.BaseLayerWitness 156) = logical 219 :=
    placed agreement (position := 219) (by kernel_rfl)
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
  simp only [operand67, NativeLookups.Input.fields, sourceFields67, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p203, p211, p219, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement67 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup67).Contains (Verification.environment logical) ↔
      ∃ index, operand67.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields67 physical logical agreement]
  exact source_semantics67 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields68 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand68.input.fields physical = sourceFields68 logical := by
  have p204 : physical (.BaseLayerWitness 141) = logical 204 :=
    placed agreement (position := 204) (by kernel_rfl)
  have p212 : physical (.BaseLayerWitness 149) = logical 212 :=
    placed agreement (position := 212) (by kernel_rfl)
  have p220 : physical (.BaseLayerWitness 157) = logical 220 :=
    placed agreement (position := 220) (by kernel_rfl)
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
  simp only [operand68, NativeLookups.Input.fields, sourceFields68, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p204, p212, p220, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement68 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup68).Contains (Verification.environment logical) ↔
      ∃ index, operand68.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields68 physical logical agreement]
  exact source_semantics68 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields69 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand69.input.fields physical = sourceFields69 logical := by
  have p205 : physical (.BaseLayerWitness 142) = logical 205 :=
    placed agreement (position := 205) (by kernel_rfl)
  have p213 : physical (.BaseLayerWitness 150) = logical 213 :=
    placed agreement (position := 213) (by kernel_rfl)
  have p221 : physical (.BaseLayerWitness 158) = logical 221 :=
    placed agreement (position := 221) (by kernel_rfl)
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
  simp only [operand69, NativeLookups.Input.fields, sourceFields69, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p205, p213, p221, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement69 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup69).Contains (Verification.environment logical) ↔
      ∃ index, operand69.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields69 physical logical agreement]
  exact source_semantics69 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields70 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand70.input.fields physical = sourceFields70 logical := by
  have p13 : physical (.BaseLayerMemory 8) = logical 13 :=
    placed agreement (position := 13) (by kernel_rfl)
  simp only [operand70, NativeLookups.Input.fields, sourceFields70]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p13]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement70 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup70).Contains (Verification.environment logical) ↔
      ∃ index, operand70.input.fields physical = LegacyCompleteness.rows 2 index := by
  rw [fields70 physical logical agreement]
  exact source_semantics70 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
