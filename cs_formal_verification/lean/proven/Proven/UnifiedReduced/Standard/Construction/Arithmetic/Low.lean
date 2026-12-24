module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.OperandNatural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem low_zero (profile : Profile) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (pcFits : s.pc < 4294967296) :
    (residual profile mode 4).eval
      (Verification.environment (s.frame.apply (assignment mode s.pc args))) = 0 := by
  have equations := operand_equations mode s.pc args pcFits
  cases mode
  all_goals simp only [reduceCtorEq, ↓reduceIte] at equations
  all_goals
    have low := congrArg (fun n : Nat => (n : ZMod profile.modulus)) equations.1
    dsimp only [residual, v, add, mul, sub, Expression.eval, Verification.environment,
      Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.Parameters.frame,
      assignment, Mode.selector, Mode.readsFirst, Mode.usesImmediate, result, carryLow,
      carryHigh, extraLow, extraHigh, leftValue, rightValue, extraValue, readFirst, readSecond] at low ⊢
    norm_num
    simp only [Expression.eval, Modular.FrameConstruction.Frame.apply,
      assignment, Mode.selector, Mode.readsFirst, Mode.usesImmediate, result, carryLow,
      extraLow, leftValue, rightValue, extraValue, readFirst, readSecond]
    push_cast at low
    norm_num at low ⊢
    linear_combination low


end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
