module
public import Proven.Compiler.CPUCompleteness.Jump.SourceBridge

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem native_of_unified_equations (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (holds : ∀ e ∈ Airbender.Compiler.CPUCompleteness.Jump.source, e.eval (Verification.environment logical) = 0) :
    ∃ physical, Holds Captures.JumpBranch.imported.circuit physical ∧
      PlacementAgreement Captures.JumpBranch.imported.circuit physical (project mode logical) :=
  NativeExtension.JumpBranch.native_of_equations (project mode logical) (equations mode logical compatible holds)

end Airbender.Compiler.CPUCompleteness.Jump
