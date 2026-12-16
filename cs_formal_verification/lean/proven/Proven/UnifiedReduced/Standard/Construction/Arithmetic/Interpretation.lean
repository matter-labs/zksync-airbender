module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Model
public import Proven.UnifiedReduced.Modular.FrameConstruction.Transport

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem spectator_value {p : Nat} [Fact p.Prime] (mode : Mode) (s : Parameters) (args : Arguments) :
    (symbols (p := p) mode 78).eval (Verification.environment (s.frame.apply (assignment mode s.pc args))) =
      s.frame.apply (assignment mode s.pc args) 78 := by
  cases mode
  all_goals dsimp [symbols, Mode.selector, Mode.readsFirst, Mode.usesImmediate,
    Modular.FrameConstruction.columns, Frame.apply, assignment, readFirst, readSecond,
    word, v, add, mul, Expression.eval, Verification.environment]
  all_goals norm_num
  all_goals rw [Modular.Construction.limbs, Modular.Construction.limbs]
  all_goals simp

theorem symbols_value {p : Nat} [Fact p.Prime] (mode : Mode) (s : Parameters) (args : Arguments)
    (i : Fin 137) :
    (symbols (p := p) mode i.val).eval (Verification.environment (s.frame.apply (assignment mode s.pc args))) =
      s.frame.apply (assignment mode s.pc args) i.val := by
  fin_cases i <;> first
    | exact spectator_value mode s args
    | cases mode <;> first
      | rfl
      | dsimp [symbols, Mode.selector, Mode.readsFirst, Mode.usesImmediate,
          Modular.FrameConstruction.columns, Frame.apply, assignment, readFirst, readSecond,
          extraLow, extraHigh, v, Expression.eval, Verification.environment]
        norm_num

theorem interpreted {p : Nat} [Fact p.Prime] (mode : Mode) (s : Parameters) (args : Arguments)
    (e : Expression (ZMod p)) (scope : ∀ i ∈ Compiler.CleanExpression.inputs e, i < 137) :
    (substitute (symbols mode) e).eval
        (Verification.environment (s.frame.apply (assignment mode s.pc args))) =
      e.eval (Verification.environment (s.frame.apply (assignment mode s.pc args))) := by
  rw [substitute_eval]
  exact Modular.FrameConstruction.eval_congr e _ _
    (fun i hi => symbols_value mode s args ⟨i, scope i hi⟩)

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
