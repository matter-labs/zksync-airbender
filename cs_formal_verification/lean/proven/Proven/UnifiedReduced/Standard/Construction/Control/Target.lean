module
public import Proven.UnifiedReduced.Standard.Construction.Control.Alignment

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true

def cleanTarget (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) : Nat :=
  target mode s args - target mode s args % 4

theorem clean_target_bound (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    cleanTarget mode s args < 4294967296 :=
  lt_of_le_of_lt (Nat.sub_le _ _) (target_bound mode s args)

theorem clean_target_limbs (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    cleanTarget mode s args % 65536 = target mode s args % 65536 - target mode s args % 65536 % 4 ∧
    cleanTarget mode s args / 65536 = target mode s args / 65536 := by
  unfold cleanTarget
  omega

end Airbender.UnifiedReduced.Standard.Construction.Control
