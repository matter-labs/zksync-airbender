module
public import Human.Helpers.Completeness
public import Proven.Compiler.NativeExtension.Unified

@[expose] public section
namespace Airbender.Compiler.NativeExtension.Unified
open NativeArithmetic
set_option warningAsError true

/-- The captured BabyBear compiler extends every satisfying source assignment while
    preserving all public logical placements, using the common completeness interface. -/
theorem arithmetic_complete : Properties.Completeness
    (fun (logical : Nat → F) (_ : Unit) (physical : GKRAddress → F) =>
      Holds Captures.Unified.imported.circuit physical ∧
        PlacementAgreement Captures.Unified.imported.circuit physical logical)
    (fun logical _ => Satisfies FullArithmeticNative.UnifiedCached.native.artifact.source
      (inputValues logical)) := by
  intro logical _ holds
  exact extension_preserves logical holds

end Airbender.Compiler.NativeExtension.Unified
