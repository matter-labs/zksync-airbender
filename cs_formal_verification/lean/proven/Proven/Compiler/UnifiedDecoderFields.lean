module
public import Proven.Compiler.UnifiedLookupShape.Data
public import Proven.UnifiedReduced.ArtifactChecks

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic WorkerConstraints
open scoped BigOperators
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

private theorem flags_univ : (Finset.univ : Finset (Fin 19)) =
    {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} := by decide +kernel

/-- The native decoder operand retains the complete shared nine-field query
    and its actual discriminator. -/
theorem decoder_fields (logical : Nat → F) : sourceFields18 logical =
    (Trace.nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
      UnifiedReduced.importedConstraintsDecoderColumns logical).toList ++ [46] := by
  norm_num [sourceFields18, Import.expression, Import.sum, Import.product, Import.constant,
    Expression.eval, Verification.environment, Artifact.signedCoefficient, Coefficient.canonical,
    Fp.ofNat, montgomeryInverse, babyBearModulus, Trace.nativeDecoderQuery,
    UnifiedReduced.importedConstraintsTraceColumns, UnifiedReduced.importedConstraintsDecoderColumns,
    Fin.sum_univ_succ, CircuitField.canonical, CircuitField.signedScalar, CircuitField.babyBear, babyBear_inverse]
  rw [flags_univ]
  norm_num [UnifiedReduced.importedConstraintsDecoderColumns]
  ring

end Airbender.Compiler.CPUWitnesses.Unified.Completeness
