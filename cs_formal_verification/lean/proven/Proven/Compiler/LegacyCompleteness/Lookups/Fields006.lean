module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries004

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields48 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand48.input.fields physical = sourceFields48 logical := by
  have p152 : physical (.BaseLayerWitness 89) = logical 152 :=
    placed agreement (position := 152) (by kernel_rfl)
  have p160 : physical (.BaseLayerWitness 97) = logical 160 :=
    placed agreement (position := 160) (by kernel_rfl)
  have p168 : physical (.BaseLayerWitness 105) = logical 168 :=
    placed agreement (position := 168) (by kernel_rfl)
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
  simp only [operand48, NativeLookups.Input.fields, sourceFields48, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p152, p160, p168, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement48 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup48).Contains (Verification.environment logical) ↔
      ∃ index, operand48.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields48 physical logical agreement]
  exact source_semantics48 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields49 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand49.input.fields physical = sourceFields49 logical := by
  have p153 : physical (.BaseLayerWitness 90) = logical 153 :=
    placed agreement (position := 153) (by kernel_rfl)
  have p161 : physical (.BaseLayerWitness 98) = logical 161 :=
    placed agreement (position := 161) (by kernel_rfl)
  have p169 : physical (.BaseLayerWitness 106) = logical 169 :=
    placed agreement (position := 169) (by kernel_rfl)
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
  simp only [operand49, NativeLookups.Input.fields, sourceFields49, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p153, p161, p169, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement49 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup49).Contains (Verification.environment logical) ↔
      ∃ index, operand49.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields49 physical logical agreement]
  exact source_semantics49 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields50 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand50.input.fields physical = sourceFields50 logical := by
  have p154 : physical (.BaseLayerWitness 91) = logical 154 :=
    placed agreement (position := 154) (by kernel_rfl)
  have p162 : physical (.BaseLayerWitness 99) = logical 162 :=
    placed agreement (position := 162) (by kernel_rfl)
  have p170 : physical (.BaseLayerWitness 107) = logical 170 :=
    placed agreement (position := 170) (by kernel_rfl)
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
  simp only [operand50, NativeLookups.Input.fields, sourceFields50, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p154, p162, p170, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement50 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup50).Contains (Verification.environment logical) ↔
      ∃ index, operand50.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields50 physical logical agreement]
  exact source_semantics50 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields51 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand51.input.fields physical = sourceFields51 logical := by
  have p155 : physical (.BaseLayerWitness 92) = logical 155 :=
    placed agreement (position := 155) (by kernel_rfl)
  have p163 : physical (.BaseLayerWitness 100) = logical 163 :=
    placed agreement (position := 163) (by kernel_rfl)
  have p171 : physical (.BaseLayerWitness 108) = logical 171 :=
    placed agreement (position := 171) (by kernel_rfl)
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
  simp only [operand51, NativeLookups.Input.fields, sourceFields51, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p155, p163, p171, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement51 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup51).Contains (Verification.environment logical) ↔
      ∃ index, operand51.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields51 physical logical agreement]
  exact source_semantics51 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields52 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand52.input.fields physical = sourceFields52 logical := by
  have p156 : physical (.BaseLayerWitness 93) = logical 156 :=
    placed agreement (position := 156) (by kernel_rfl)
  have p164 : physical (.BaseLayerWitness 101) = logical 164 :=
    placed agreement (position := 164) (by kernel_rfl)
  have p172 : physical (.BaseLayerWitness 109) = logical 172 :=
    placed agreement (position := 172) (by kernel_rfl)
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
  simp only [operand52, NativeLookups.Input.fields, sourceFields52, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p156, p164, p172, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement52 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup52).Contains (Verification.environment logical) ↔
      ∃ index, operand52.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields52 physical logical agreement]
  exact source_semantics52 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields53 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand53.input.fields physical = sourceFields53 logical := by
  have p157 : physical (.BaseLayerWitness 94) = logical 157 :=
    placed agreement (position := 157) (by kernel_rfl)
  have p165 : physical (.BaseLayerWitness 102) = logical 165 :=
    placed agreement (position := 165) (by kernel_rfl)
  have p173 : physical (.BaseLayerWitness 110) = logical 173 :=
    placed agreement (position := 173) (by kernel_rfl)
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
  simp only [operand53, NativeLookups.Input.fields, sourceFields53, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p157, p165, p173, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement53 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup53).Contains (Verification.environment logical) ↔
      ∃ index, operand53.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields53 physical logical agreement]
  exact source_semantics53 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields54 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand54.input.fields physical = sourceFields54 logical := by
  have p174 : physical (.BaseLayerWitness 111) = logical 174 :=
    placed agreement (position := 174) (by kernel_rfl)
  have p182 : physical (.BaseLayerWitness 119) = logical 182 :=
    placed agreement (position := 182) (by kernel_rfl)
  have p190 : physical (.BaseLayerWitness 127) = logical 190 :=
    placed agreement (position := 190) (by kernel_rfl)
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
  simp only [operand54, NativeLookups.Input.fields, sourceFields54, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p174, p182, p190, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement54 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup54).Contains (Verification.environment logical) ↔
      ∃ index, operand54.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields54 physical logical agreement]
  exact source_semantics54 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields55 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand55.input.fields physical = sourceFields55 logical := by
  have p175 : physical (.BaseLayerWitness 112) = logical 175 :=
    placed agreement (position := 175) (by kernel_rfl)
  have p183 : physical (.BaseLayerWitness 120) = logical 183 :=
    placed agreement (position := 183) (by kernel_rfl)
  have p191 : physical (.BaseLayerWitness 128) = logical 191 :=
    placed agreement (position := 191) (by kernel_rfl)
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
  simp only [operand55, NativeLookups.Input.fields, sourceFields55, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p175, p183, p191, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement55 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup55).Contains (Verification.environment logical) ↔
      ∃ index, operand55.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields55 physical logical agreement]
  exact source_semantics55 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
