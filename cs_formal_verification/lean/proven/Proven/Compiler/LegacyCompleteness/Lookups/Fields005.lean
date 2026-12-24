module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries003

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields40 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand40.input.fields physical = sourceFields40 logical := by
  have p128 : physical (.BaseLayerWitness 65) = logical 128 :=
    placed agreement (position := 128) (by kernel_rfl)
  have p136 : physical (.BaseLayerWitness 73) = logical 136 :=
    placed agreement (position := 136) (by kernel_rfl)
  have p144 : physical (.BaseLayerWitness 81) = logical 144 :=
    placed agreement (position := 144) (by kernel_rfl)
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
  simp only [operand40, NativeLookups.Input.fields, sourceFields40, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p128, p136, p144, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement40 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup40).Contains (Verification.environment logical) ↔
      ∃ index, operand40.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields40 physical logical agreement]
  exact source_semantics40 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields41 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand41.input.fields physical = sourceFields41 logical := by
  have p129 : physical (.BaseLayerWitness 66) = logical 129 :=
    placed agreement (position := 129) (by kernel_rfl)
  have p137 : physical (.BaseLayerWitness 74) = logical 137 :=
    placed agreement (position := 137) (by kernel_rfl)
  have p145 : physical (.BaseLayerWitness 82) = logical 145 :=
    placed agreement (position := 145) (by kernel_rfl)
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
  simp only [operand41, NativeLookups.Input.fields, sourceFields41, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p129, p137, p145, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement41 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup41).Contains (Verification.environment logical) ↔
      ∃ index, operand41.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields41 physical logical agreement]
  exact source_semantics41 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields42 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand42.input.fields physical = sourceFields42 logical := by
  have p130 : physical (.BaseLayerWitness 67) = logical 130 :=
    placed agreement (position := 130) (by kernel_rfl)
  have p138 : physical (.BaseLayerWitness 75) = logical 138 :=
    placed agreement (position := 138) (by kernel_rfl)
  have p146 : physical (.BaseLayerWitness 83) = logical 146 :=
    placed agreement (position := 146) (by kernel_rfl)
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
  simp only [operand42, NativeLookups.Input.fields, sourceFields42, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p130, p138, p146, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement42 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup42).Contains (Verification.environment logical) ↔
      ∃ index, operand42.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields42 physical logical agreement]
  exact source_semantics42 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields43 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand43.input.fields physical = sourceFields43 logical := by
  have p131 : physical (.BaseLayerWitness 68) = logical 131 :=
    placed agreement (position := 131) (by kernel_rfl)
  have p139 : physical (.BaseLayerWitness 76) = logical 139 :=
    placed agreement (position := 139) (by kernel_rfl)
  have p147 : physical (.BaseLayerWitness 84) = logical 147 :=
    placed agreement (position := 147) (by kernel_rfl)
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
  simp only [operand43, NativeLookups.Input.fields, sourceFields43, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p131, p139, p147, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement43 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup43).Contains (Verification.environment logical) ↔
      ∃ index, operand43.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields43 physical logical agreement]
  exact source_semantics43 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields44 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand44.input.fields physical = sourceFields44 logical := by
  have p132 : physical (.BaseLayerWitness 69) = logical 132 :=
    placed agreement (position := 132) (by kernel_rfl)
  have p140 : physical (.BaseLayerWitness 77) = logical 140 :=
    placed agreement (position := 140) (by kernel_rfl)
  have p148 : physical (.BaseLayerWitness 85) = logical 148 :=
    placed agreement (position := 148) (by kernel_rfl)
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
  simp only [operand44, NativeLookups.Input.fields, sourceFields44, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p132, p140, p148, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement44 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup44).Contains (Verification.environment logical) ↔
      ∃ index, operand44.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields44 physical logical agreement]
  exact source_semantics44 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields45 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand45.input.fields physical = sourceFields45 logical := by
  have p133 : physical (.BaseLayerWitness 70) = logical 133 :=
    placed agreement (position := 133) (by kernel_rfl)
  have p141 : physical (.BaseLayerWitness 78) = logical 141 :=
    placed agreement (position := 141) (by kernel_rfl)
  have p149 : physical (.BaseLayerWitness 86) = logical 149 :=
    placed agreement (position := 149) (by kernel_rfl)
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
  simp only [operand45, NativeLookups.Input.fields, sourceFields45, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p133, p141, p149, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement45 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup45).Contains (Verification.environment logical) ↔
      ∃ index, operand45.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields45 physical logical agreement]
  exact source_semantics45 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields46 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand46.input.fields physical = sourceFields46 logical := by
  have p150 : physical (.BaseLayerWitness 87) = logical 150 :=
    placed agreement (position := 150) (by kernel_rfl)
  have p158 : physical (.BaseLayerWitness 95) = logical 158 :=
    placed agreement (position := 158) (by kernel_rfl)
  have p166 : physical (.BaseLayerWitness 103) = logical 166 :=
    placed agreement (position := 166) (by kernel_rfl)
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
  simp only [operand46, NativeLookups.Input.fields, sourceFields46, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p150, p158, p166, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement46 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup46).Contains (Verification.environment logical) ↔
      ∃ index, operand46.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields46 physical logical agreement]
  exact source_semantics46 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields47 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand47.input.fields physical = sourceFields47 logical := by
  have p151 : physical (.BaseLayerWitness 88) = logical 151 :=
    placed agreement (position := 151) (by kernel_rfl)
  have p159 : physical (.BaseLayerWitness 96) = logical 159 :=
    placed agreement (position := 159) (by kernel_rfl)
  have p167 : physical (.BaseLayerWitness 104) = logical 167 :=
    placed agreement (position := 167) (by kernel_rfl)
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
  simp only [operand47, NativeLookups.Input.fields, sourceFields47, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p151, p159, p167, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement47 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup47).Contains (Verification.environment logical) ↔
      ∃ index, operand47.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields47 physical logical agreement]
  exact source_semantics47 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
