module
public import Proven.Bigint.Construction.Equations
public import Proven.Compiler.WorkerSourceCompleteness.Bigint

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct every cached bigint scalar gate and retain every logical source
    placement. Public lookup and clock obligations are proved separately. -/
theorem native_scalar (args : Arguments) :
    ∃ physical, Compiler.NativeArithmetic.Holds Compiler.Captures.Bigint.imported.circuit physical ∧
      Compiler.NativeArithmetic.PlacementAgreement Compiler.Captures.Bigint.imported.circuit physical (assignment args) := by
  apply Compiler.NativeExtension.Bigint.native_of_equations
  exact equations args setupTable

end Airbender.Bigint.Construction
