module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option maxRecDepth 32768

theorem checked (profile : Profile) (mode : Mode) : check profile mode = true := by
  cases profile <;> cases mode <;> kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
