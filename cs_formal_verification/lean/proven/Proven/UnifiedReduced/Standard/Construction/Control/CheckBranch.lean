module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Control.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true
set_option maxRecDepth 32768

theorem checked_branch (profile : Profile) (zero : Bool) : check profile .branch zero = true := by
  cases profile <;> cases zero <;> kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Control
