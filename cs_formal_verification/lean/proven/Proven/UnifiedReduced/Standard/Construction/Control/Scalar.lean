module
public import Proven.UnifiedReduced.Standard.Construction.Control.FieldLaws

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

attribute [local simp] residual incrementLow incrementHigh Arithmetic.add Arithmetic.sub Arithmetic.mul Arithmetic.v
  Expression.eval Verification.environment Modular.FrameConstruction.Frame.apply raw cleanFrame

theorem low_equation (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (residual profile mode.family 12).eval (Verification.environment ((cleanFrame mode s args).apply (raw mode s args))) = 0 := by
  by_cases branch : mode.family = .branch
  · have eqn := low_subtraction profile (readFirst mode args) (readSecond mode args)
      (first_bound mode args) (second_bound mode args)
    simp only [residual, ↓reduceIte, branch]
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, raw]
    simp only [difference, lowBorrow, branch, ite_true]
    norm_num
    linear_combination eqn
  · have eqn := low_addition profile s.pc 4
    norm_num at eqn
    simp only [residual, ↓reduceIte, branch]
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, cleanFrame, Parameters.frame, raw]
    simp only [difference, lowBorrow, branch, ite_false, carry]
    norm_num
    linear_combination eqn

theorem high_equation (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (residual profile mode.family 13).eval (Verification.environment ((cleanFrame mode s args).apply (raw mode s args))) = 0 := by
  by_cases branch : mode.family = .branch
  · have eqn := high_subtraction profile (readFirst mode args) (readSecond mode args)
      (first_bound mode args) (second_bound mode args)
    simp only [residual, Nat.reduceEqDiff, ↓reduceIte, branch]
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, raw]
    simp only [difference, lowBorrow, highBorrow, branch, ite_true]
    norm_num
    linear_combination eqn
  · have eqn := high_addition profile s.pc 4
    norm_num at eqn
    simp only [residual, Nat.reduceEqDiff, ↓reduceIte, branch]
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, cleanFrame, Parameters.frame, raw]
    simp only [difference, lowBorrow, highBorrow, branch, ite_false, carry]
    norm_num
    linear_combination eqn

theorem target_low_equation (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (residual profile mode.family 16).eval (Verification.environment ((cleanFrame mode s args).apply (raw mode s args))) = 0 := by
  have eqn := low_addition profile (base mode s args) (increment mode s args)
  have bit := resolved_bit mode s args
  cases mode
  all_goals rcases bit with bit | bit
  all_goals simp [Mode.family, base, increment, bit, target, Parameters.frame] at eqn ⊢
  all_goals linear_combination eqn

theorem target_high_equation (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (residual profile mode.family 17).eval (Verification.environment ((cleanFrame mode s args).apply (raw mode s args))) = 0 := by
  have eqn := high_addition profile (base mode s args) (increment mode s args)
  have bit := resolved_bit mode s args
  cases mode
  all_goals rcases bit with bit | bit
  all_goals simp [Mode.family, base, increment, bit, target, Parameters.frame] at eqn ⊢
  all_goals linear_combination eqn

end Airbender.UnifiedReduced.Standard.Construction.Control
