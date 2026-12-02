module
public import Proven.Compiler.CPUCompleteness.Shift.SourceBridge

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem native_of_unified_equations (mode : Mode) (logical : Nat → F) (compatible : Compatible mode logical)
    (holds : ∀ e ∈ Airbender.Compiler.CPUCompleteness.Shift.source, e.eval (Verification.environment logical) = 0) :
    ∃ physical, Holds Captures.ShiftBinop.imported.circuit physical ∧
      PlacementAgreement Captures.ShiftBinop.imported.circuit physical (project mode logical) :=
  NativeExtension.ShiftBinop.native_of_equations (project mode logical) (equations mode logical compatible holds)

end Airbender.Compiler.CPUCompleteness.Shift
