module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem low_assembly (profile : Profile) (kind : Fin 4) (s : Parameters) (args : Arguments) :
    (Bytes.low true).eval (Verification.environment (s.frame.apply (raw kind args))) =
      (raw kind args 50 : ZMod profile.modulus) := by
  have equality := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (low_parts kind args)
  rw [(word_limbs (output kind args)).1] at equality
  push_cast at equality
  dsimp [Bytes.low, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
    Verification.environment, Frame.apply, raw]
  norm_num
  linear_combination -equality

theorem high_assembly (profile : Profile) (kind : Fin 4) (s : Parameters) (args : Arguments) :
    (Bytes.high true).eval (Verification.environment (s.frame.apply (raw kind args))) =
      (raw kind args 51 : ZMod profile.modulus) := by
  have equality := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (high_parts kind args)
  rw [(word_limbs (output kind args)).2] at equality
  push_cast at equality
  dsimp [Bytes.high, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
    Verification.environment, Frame.apply, raw]
  norm_num
  linear_combination -equality

theorem equations (profile : Profile) (kind : Fin 4) (s : Parameters) (args : Arguments)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile kind s args)) = 0 :=
  Bytes.equations profile true s.frame (raw kind args) (s.valid profile)
    (low_assembly profile kind s args) (high_assembly profile kind s args) setup

theorem source_byte (profile : Profile) (kind : Fin 4) (s : Parameters) (args : Arguments)
    (first : Bool) (i : Fin 4) :
    (Bytes.sourceByte profile first i).eval (Verification.environment (s.frame.apply (raw kind args))) =
      ((Binary.byte (if first then args.first else args.second) i).toNat : ZMod profile.modulus) := by
  have result := Binary.source_byte profile .xor s args first i
  cases first <;> fin_cases i
  all_goals exact result

end Airbender.UnifiedReduced.Standard.Construction.Rotate
