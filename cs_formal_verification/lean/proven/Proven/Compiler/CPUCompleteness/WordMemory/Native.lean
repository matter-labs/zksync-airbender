module
public import Proven.Compiler.CPUCompleteness.WordMemory.SourceBridge

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal arithmetic transport. Architectural constructors must derive its
    source and selector hypotheses; public completeness never assumes them. -/
theorem native_of_unified_equations (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 10 ≤ i → i < 28 → logical i = 0)
    (partition : logical 28 = 1-logical 29)
    (holds : ∀ e ∈ Airbender.Compiler.CPUCompleteness.WordMemory.source, e.eval (Verification.environment logical) = 0) :
    ∃ physical, Holds Captures.WordMemory.imported.circuit physical ∧
      PlacementAgreement Captures.WordMemory.imported.circuit physical (project logical) :=
  NativeExtension.WordMemory.native_of_equations (project logical) (equations logical active inactive partition holds)

end Airbender.Compiler.CPUCompleteness.WordMemory
