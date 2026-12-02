module
public import Proven.UnifiedReduced.Standard.Construction.Control.CheckJal
public import Proven.UnifiedReduced.Standard.Construction.Control.CheckJalr
public import Proven.UnifiedReduced.Standard.Construction.Control.CheckBranch

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true

theorem checked (profile : Profile) (family : Family) (zero : Bool) : check profile family zero = true := by
  cases family
  · exact checked_jal profile zero
  · exact checked_jalr profile zero
  · exact checked_branch profile zero

end Airbender.UnifiedReduced.Standard.Construction.Control
