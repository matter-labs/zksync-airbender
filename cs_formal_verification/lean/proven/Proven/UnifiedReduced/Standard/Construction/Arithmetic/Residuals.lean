module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Bits
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Operands
public import Proven.UnifiedReduced.Standard.Construction.Nop.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem boolean_eval {p : Nat} [Fact p.Prime] (env : Environment (ZMod p)) (column : Nat)
    (bit : env.get column * (env.get column - 1) = 0) :
    (mul (v column) (sub (v column) (.const 1))).eval env = 0 := by
  simp only [mul, sub, add, v]
  simp only [Expression.eval]
  linear_combination bit

theorem boolean_zero (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) (i : Fin 4) :
    (residual profile mode (110 + i.val)).eval
      (Verification.environment (s.frame.apply (assignment mode s.pc args))) = 0 := by
  fin_cases i
  · simp only [residual, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
    apply boolean_eval
    exact column_bit mode s args 0
  · simp only [residual, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
    apply boolean_eval
    exact column_bit mode s args 1
  · by_cases tri : mode = .triAdd
    · simp only [residual, tri, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, and_self]
      apply boolean_eval
      exact column_bit .triAdd s args 2
    · simp [residual, tri, Nop.residual, Expression.eval]
  · by_cases tri : mode = .triAdd
    · simp only [residual, tri, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, and_self]
      apply boolean_eval
      exact column_bit .triAdd s args 3
    · simp [residual, tri, Nop.residual, Expression.eval]

theorem frame_residual (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) (i : Nat) :
    (Nop.residual profile i).eval (Verification.environment (s.frame.apply (assignment mode s.pc args))) =
      (Nop.residual profile i).eval (Verification.environment (s.frame.apply Nop.assignment)) := by
  unfold Nop.residual
  split_ifs <;> rfl

theorem residual_zero (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (pcFits : s.pc < 4294967296) (i : Nat) :
    (residual profile mode i).eval (Verification.environment (s.frame.apply (assignment mode s.pc args))) = 0 := by
  by_cases h4 : i = 4
  · subst i; exact low_zero profile mode s args pcFits
  by_cases h5 : i = 5
  · subst i; exact high_zero profile mode s args pcFits
  by_cases h110 : i = 110
  · subst i; exact boolean_zero profile mode s args 0
  by_cases h111 : i = 111
  · subst i; exact boolean_zero profile mode s args 1
  by_cases h112 : i = 112
  · subst i; exact boolean_zero profile mode s args 2
  by_cases h113 : i = 113
  · subst i; exact boolean_zero profile mode s args 3
  simp only [residual, h4, h5, h110, h111, h112, h113, false_and, ↓reduceIte]
  exact (frame_residual profile mode s args i).trans (Nop.residual_zero profile s.frame (s.valid profile) i)

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
