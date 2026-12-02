module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Bytes
set_option warningAsError true
set_option maxRecDepth 32768

theorem checked (profile : Profile) (binary : Bool) : check profile binary = true := by
  cases profile <;> cases binary <;> kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Bytes
