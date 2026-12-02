module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Caller.Construction.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Standard
set_option warningAsError true
set_option maxRecDepth 32768

theorem checked : check .babyBear = true := by kernel_rfl

end Airbender.UnifiedReduced.Caller.Construction
