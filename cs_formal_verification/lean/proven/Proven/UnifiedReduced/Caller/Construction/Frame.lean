module
public import Proven.UnifiedReduced.Caller.Construction.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.Arithmetic

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Standard Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def frame {p : Nat} (s : Parameters) (csr : Nat) : Frame (ZMod p) :=
  {s.frame with rs2 := (csr : ZMod p)}

theorem frame_valid (s : Parameters) (csr : Nat) : (frame s csr).Valid .babyBear := by
  have valid := s.valid .babyBear
  exact ⟨valid.pcLow,valid.pcHigh,valid.pcBoolean,valid.clockBoolean,valid.clockHigh,valid.borrowBoolean⟩

theorem virtual_zero {p : Nat} (s : Parameters) (csr : Nat) (virtual : s.previous 1 = 0) :
    (frame (p := p) s csr).previous 1 = (0,0) := by
  simp [frame,Parameters.frame,virtual,Trace.Construction.Clock.encode]

end Airbender.UnifiedReduced.Caller.Construction
