module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Nop.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop
set_option warningAsError true
set_option maxRecDepth 32768

theorem checked (profile : Profile) : check profile = true := by
  cases profile <;> kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Nop
