module
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Bytes
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Materialization retains the supplied architectural frame. -/
theorem framed (profile : Profile) (binary : Bool) (frame : Frame (ZMod profile.modulus))
    (base : Nat → ZMod profile.modulus) :
    frame.apply (materialize profile binary (frame.apply base)) = materialize profile binary (frame.apply base) := by
  funext i
  unfold Frame.apply
  split <;> rfl

end Airbender.UnifiedReduced.Standard.Construction.Bytes
