module
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries002
public import Proven.Compiler.LegacyCompleteness.Lookups.Queries003

@[expose] public section
set_option warningAsError true
namespace Airbender.Compiler.LegacyCompleteness.Lookups
open Airbender.Compiler.WorkerConstraints NativeArithmetic NativeWorkerLookups
set_option maxRecDepth 32768

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields32 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand32.input.fields physical = sourceFields32 logical := by
  have p104 : physical (.BaseLayerWitness 41) = logical 104 :=
    placed agreement (position := 104) (by kernel_rfl)
  have p112 : physical (.BaseLayerWitness 49) = logical 112 :=
    placed agreement (position := 112) (by kernel_rfl)
  have p120 : physical (.BaseLayerWitness 57) = logical 120 :=
    placed agreement (position := 120) (by kernel_rfl)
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
  simp only [operand32, NativeLookups.Input.fields, sourceFields32, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p104, p112, p120, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement32 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup32).Contains (Verification.environment logical) ↔
      ∃ index, operand32.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields32 physical logical agreement]
  exact source_semantics32 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields33 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand33.input.fields physical = sourceFields33 logical := by
  have p105 : physical (.BaseLayerWitness 42) = logical 105 :=
    placed agreement (position := 105) (by kernel_rfl)
  have p113 : physical (.BaseLayerWitness 50) = logical 113 :=
    placed agreement (position := 113) (by kernel_rfl)
  have p121 : physical (.BaseLayerWitness 58) = logical 121 :=
    placed agreement (position := 121) (by kernel_rfl)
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
  simp only [operand33, NativeLookups.Input.fields, sourceFields33, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p105, p113, p121, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement33 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup33).Contains (Verification.environment logical) ↔
      ∃ index, operand33.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields33 physical logical agreement]
  exact source_semantics33 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields34 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand34.input.fields physical = sourceFields34 logical := by
  have p106 : physical (.BaseLayerWitness 43) = logical 106 :=
    placed agreement (position := 106) (by kernel_rfl)
  have p114 : physical (.BaseLayerWitness 51) = logical 114 :=
    placed agreement (position := 114) (by kernel_rfl)
  have p122 : physical (.BaseLayerWitness 59) = logical 122 :=
    placed agreement (position := 122) (by kernel_rfl)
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
  simp only [operand34, NativeLookups.Input.fields, sourceFields34, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p106, p114, p122, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement34 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup34).Contains (Verification.environment logical) ↔
      ∃ index, operand34.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields34 physical logical agreement]
  exact source_semantics34 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields35 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand35.input.fields physical = sourceFields35 logical := by
  have p107 : physical (.BaseLayerWitness 44) = logical 107 :=
    placed agreement (position := 107) (by kernel_rfl)
  have p115 : physical (.BaseLayerWitness 52) = logical 115 :=
    placed agreement (position := 115) (by kernel_rfl)
  have p123 : physical (.BaseLayerWitness 60) = logical 123 :=
    placed agreement (position := 123) (by kernel_rfl)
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
  simp only [operand35, NativeLookups.Input.fields, sourceFields35, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p107, p115, p123, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement35 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup35).Contains (Verification.environment logical) ↔
      ∃ index, operand35.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields35 physical logical agreement]
  exact source_semantics35 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields36 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand36.input.fields physical = sourceFields36 logical := by
  have p108 : physical (.BaseLayerWitness 45) = logical 108 :=
    placed agreement (position := 108) (by kernel_rfl)
  have p116 : physical (.BaseLayerWitness 53) = logical 116 :=
    placed agreement (position := 116) (by kernel_rfl)
  have p124 : physical (.BaseLayerWitness 61) = logical 124 :=
    placed agreement (position := 124) (by kernel_rfl)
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
  simp only [operand36, NativeLookups.Input.fields, sourceFields36, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p108, p116, p124, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement36 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup36).Contains (Verification.environment logical) ↔
      ∃ index, operand36.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields36 physical logical agreement]
  exact source_semantics36 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields37 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand37.input.fields physical = sourceFields37 logical := by
  have p109 : physical (.BaseLayerWitness 46) = logical 109 :=
    placed agreement (position := 109) (by kernel_rfl)
  have p117 : physical (.BaseLayerWitness 54) = logical 117 :=
    placed agreement (position := 117) (by kernel_rfl)
  have p125 : physical (.BaseLayerWitness 62) = logical 125 :=
    placed agreement (position := 125) (by kernel_rfl)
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
  simp only [operand37, NativeLookups.Input.fields, sourceFields37, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p109, p117, p125, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement37 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup37).Contains (Verification.environment logical) ↔
      ∃ index, operand37.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields37 physical logical agreement]
  exact source_semantics37 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields38 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand38.input.fields physical = sourceFields38 logical := by
  have p126 : physical (.BaseLayerWitness 63) = logical 126 :=
    placed agreement (position := 126) (by kernel_rfl)
  have p134 : physical (.BaseLayerWitness 71) = logical 134 :=
    placed agreement (position := 134) (by kernel_rfl)
  have p142 : physical (.BaseLayerWitness 79) = logical 142 :=
    placed agreement (position := 142) (by kernel_rfl)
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
  simp only [operand38, NativeLookups.Input.fields, sourceFields38, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p126, p134, p142, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement38 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup38).Contains (Verification.environment logical) ↔
      ∃ index, operand38.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields38 physical logical agreement]
  exact source_semantics38 logical

/-- The native tuple uses exactly the source lookup columns. -/
theorem fields39 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    operand39.input.fields physical = sourceFields39 logical := by
  have p127 : physical (.BaseLayerWitness 64) = logical 127 :=
    placed agreement (position := 127) (by kernel_rfl)
  have p135 : physical (.BaseLayerWitness 72) = logical 135 :=
    placed agreement (position := 135) (by kernel_rfl)
  have p143 : physical (.BaseLayerWitness 80) = logical 143 :=
    placed agreement (position := 143) (by kernel_rfl)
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
  simp only [operand39, NativeLookups.Input.fields, sourceFields39, List.map_cons, List.map_nil]
  simp only [linear, ← Array.foldl_toList, List.foldl_cons, List.foldl_nil, Import.expression, Import.sum, Import.product, Import.constant, Expression.eval, Verification.environment]
  rw [p127, p135, p143, p63, p64, p65, p66, p67, p68, p69]
  simp only [coefficient_value]
  norm_num [Artifact.signedCoefficient, CircuitField.signedScalar, CircuitField.canonical,
    CircuitField.montgomeryInverse, CircuitField.babyBear, Coefficient.canonical, Fp.ofNat, montgomeryInverse, babyBearModulus]

/-- Source membership is equivalent to the actual placed native tuple membership. -/
theorem refinement39 (physical : GKRAddress → F) (logical : Nat → F)
    (agreement : PlacementAgreement (Captures.Keccak.imported.circuit) physical logical) :
    (sourceLookup39).Contains (Verification.environment logical) ↔
      ∃ index, operand39.input.fields physical = LegacyCompleteness.rows 0 index := by
  rw [fields39 physical logical agreement]
  exact source_semantics39 logical


end Airbender.Compiler.LegacyCompleteness.Lookups
