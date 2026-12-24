module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Memory.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
set_option warningAsError true
set_option maxRecDepth 32768

theorem checked (profile : Profile) (store : Bool) : check profile store = true := by
  cases profile <;> cases store <;> kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Memory
