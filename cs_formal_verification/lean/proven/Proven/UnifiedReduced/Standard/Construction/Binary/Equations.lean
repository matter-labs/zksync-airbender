module
public import Proven.UnifiedReduced.Standard.Construction.Binary.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem low_assembly (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (Bytes.low true).eval (Verification.environment (s.frame.apply (raw mode args))) =
      (raw mode args 50 : ZMod profile.modulus) := by
  dsimp [Bytes.low, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
    Verification.environment, Frame.apply, raw, low]
  push_cast
  ring

theorem high_assembly (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (Bytes.high true).eval (Verification.environment (s.frame.apply (raw mode args))) =
      (raw mode args 51 : ZMod profile.modulus) := by
  dsimp [Bytes.high, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
    Verification.environment, Frame.apply, raw, high]
  push_cast
  ring

/-- XOR, OR and AND construct every source scalar assertion in both hosts. -/
theorem equations (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile mode s args)) = 0 :=
  Bytes.equations profile true s.frame (raw mode args) (s.valid profile)
    (low_assembly profile mode s args) (high_assembly profile mode s args) setup

end Airbender.UnifiedReduced.Standard.Construction.Binary
