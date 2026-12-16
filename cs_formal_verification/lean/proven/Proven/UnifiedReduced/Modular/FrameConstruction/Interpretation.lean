module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Model
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Disjoint symbolic coordinates for the old arithmetic values and the new frame. -/
def valuation (frame : Frame F) (base : Nat → F) (i : Nat) : F :=
  if i < 137 then base i else frame.apply base (i - 137)

theorem symbolicBase_value {p : Nat} [Fact p.Prime] (op : Opcode) (a b old : BitVec 32) (frame : Frame (ZMod p)) (i : Fin 137) :
    (symbolicBase op i.val).eval (Verification.environment (valuation frame (Construction.assignment op a b old))) =
      Construction.assignment op a b old i.val := by
  fin_cases i <;> cases op <;> rfl

theorem symbolicFrame_value {p : Nat} [Fact p.Prime] (op : Opcode) (a b old : BitVec 32) (frame : Frame (ZMod p)) (i : Fin 137) :
    (symbolicFrame op i.val).eval (Verification.environment (valuation frame (Construction.assignment op a b old))) =
      frame.apply (Construction.assignment op a b old) i.val := by
  have base := symbolicBase_value op a b old frame i
  fin_cases i <;> first
    | exact base
    | rfl

end Airbender.UnifiedReduced.Modular.FrameConstruction
