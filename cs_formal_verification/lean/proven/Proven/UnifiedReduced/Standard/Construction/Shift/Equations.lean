module
public import Proven.UnifiedReduced.Standard.Construction.Shift.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Shift
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem low_assembly (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (Bytes.low false).eval (Verification.environment (s.frame.apply (raw mode args))) =
      (raw mode args 50 : ZMod profile.modulus) := by
  have equality := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (low_parts mode args)
  push_cast at equality
  dsimp [Bytes.low, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
    Verification.environment, Frame.apply, raw]
  norm_num
  linear_combination -equality

theorem high_assembly (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (Bytes.high false).eval (Verification.environment (s.frame.apply (raw mode args))) =
      (raw mode args 51 : ZMod profile.modulus) := by
  have equality := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (high_parts mode args)
  push_cast at equality
  dsimp [Bytes.high, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
    Verification.environment, Frame.apply, raw]
  norm_num
  linear_combination -equality

theorem equations (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile mode s args)) = 0 :=
  Bytes.equations profile false s.frame (raw mode args) (s.valid profile)
    (low_assembly profile mode s args) (high_assembly profile mode s args) setup

theorem source_byte (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (first : Bool) (i : Fin 4) :
    (Bytes.sourceByte profile first i).eval (Verification.environment (s.frame.apply (raw mode args))) =
      ((Binary.byte (if first then args.first else readSecond mode args) i).toNat : ZMod profile.modulus) := by
  have result := Binary.source_byte profile .xor s (helperArguments mode args) first i
  cases first <;> fin_cases i
  all_goals exact result

end Airbender.UnifiedReduced.Standard.Construction.Shift
