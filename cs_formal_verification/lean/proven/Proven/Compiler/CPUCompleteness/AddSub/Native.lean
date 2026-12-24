module
public import Proven.Compiler.CPUCompleteness.AddSub.SourceBridge

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal arithmetic transport. Architectural constructors must derive its
    source and selector hypotheses; public completeness never assumes them. -/
theorem native_of_unified_equations (logical : Nat → F) (active : logical 4 = 1)
    (inactive : ∀ i, 20 ≤ i → i < 30 → logical i = 0)
    (holds : ∀ e ∈ Airbender.Compiler.CPUCompleteness.AddSub.source, e.eval (Verification.environment logical) = 0) :
    ∃ physical, Holds Captures.AddSub.imported.circuit physical ∧
      PlacementAgreement Captures.AddSub.imported.circuit physical (project logical) :=
  NativeExtension.AddSub.native_of_equations (project logical) (equations logical active inactive holds)

end Airbender.Compiler.CPUCompleteness.AddSub
