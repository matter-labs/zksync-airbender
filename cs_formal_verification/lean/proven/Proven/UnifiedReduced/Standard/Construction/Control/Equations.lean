module
public import Proven.UnifiedReduced.Standard.Construction.Control.Scalar

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem helper_boolean (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) (i : Fin 5) :
    (raw mode s args (52 + i.val) : ZMod profile.modulus) * (raw mode s args (52 + i.val) - 1) = 0 := by
  have cast_bit (n : Nat) (small : n = 0 ∨ n = 1) :
      (n : ZMod profile.modulus) * ((n : ZMod profile.modulus) - 1) = 0 := by
    rcases small with rfl | rfl <;> simp
  have lowBit : lowBorrow mode s args = 0 ∨ lowBorrow mode s args = 1 := by
    have bound := Nat.mod_lt s.pc (by decide : 0 < 65536)
    unfold lowBorrow Arithmetic.borrowLow carry
    split_ifs <;> omega
  have targetBits := addition_bits (base mode s args) (increment mode s args)
    (base_bound mode s args pcFits) (increment_bound mode s args)
  fin_cases i
  · exact cast_bit _ lowBit
  · exact cast_bit _ (high_borrow_bit mode s args pcFits)
  · exact cast_bit _ targetBits.1
  · exact cast_bit _ targetBits.2
  · exact cast_bit _ (by have h := Nat.mod_lt (target mode s args % 65536 / 2) (by decide : 0 < 2); omega)

theorem frame_residual (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (i : Nat) (h85 : i ≠ 85) (h86 : i ≠ 86) :
    (Nop.residual profile i).eval (Verification.environment ((cleanFrame mode s args).apply (raw mode s args))) =
      (Nop.residual profile i).eval (Verification.environment (s.frame.apply Nop.assignment)) := by
  simp only [Nop.residual, h85, h86, ↓reduceIte]
  split_ifs <;> rfl

theorem residual_zero (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) (aligned : target mode s args % 65536 / 2 % 2 = 0) (i : Nat) :
    (residual profile mode.family i).eval (Verification.environment ((cleanFrame mode s args).apply (raw mode s args))) = 0 := by
  by_cases h12 : i = 12
  · subst i; exact low_equation profile mode s args
  by_cases h13 : i = 13
  · subst i; exact high_equation profile mode s args
  by_cases h16 : i = 16
  · subst i; exact target_low_equation profile mode s args
  by_cases h17 : i = 17
  · subst i; exact target_high_equation profile mode s args
  by_cases h18 : i = 18
  · subst i
    simp only [residual, Nat.reduceEqDiff, ↓reduceIte]
    cases mode <;> simp [Mode.family, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, raw, aligned]
  simp only [residual, h12, h13, h16, h17, h18, ↓reduceIte]
  split_ifs with bits cleanup
  · have h := helper_boolean profile mode s args pcFits ⟨i - 110, by omega⟩
    have lower := bits.1
    have upper := bits.2
    interval_cases i
    all_goals dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply]
    all_goals linear_combination h
  · rfl
  · exact (frame_residual profile mode s args i (by tauto) (by tauto)).trans
      (Nop.residual_zero profile s.frame (s.valid profile) i)

theorem equation (profile : Profile) (mode : Mode) (zero : Bool) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) (aligned : target mode s args % 65536 / 2 % 2 = 0) (i : Fin 120) :
    ((Modular.FrameConstruction.equations profile)[i.val]?.getD (.const 0)).eval
      (Verification.environment (assignment profile mode zero s args)) = 0 := by
  have entry := List.all_eq_true.mp (checked profile mode.family zero) i.val (List.mem_range.mpr i.isLt)
  obtain ⟨scopes, identity⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨newScope, residualScope⟩ := Bool.and_eq_true_iff.mp scopes
  have equality := equal_sound identity (fun j : Fin 137 => (cleanFrame mode s args).apply (raw mode s args) j.val)
  rw [Nop.polynomial_value _ _ newScope, Nop.polynomial_value _ _ residualScope,
    substitute_eval] at equality
  exact equality.trans (residual_zero profile mode s args pcFits aligned i.val)

theorem equations (profile : Profile) (mode : Mode) (zero : Bool) (s : Parameters) (args : Arguments)
    (pcFits : s.pc + 4 < 4294967296) (aligned : target mode s args % 65536 / 2 % 2 = 0)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile mode zero s args)) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hiBound : i < 120 := by simpa only [equations_length] using bound
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some, List.get_eq_getElem] using
    equation profile mode zero s args pcFits aligned ⟨i, hiBound⟩

end Airbender.UnifiedReduced.Standard.Construction.Control
