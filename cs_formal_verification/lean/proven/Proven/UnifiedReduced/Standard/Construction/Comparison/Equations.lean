module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem low_subtraction (profile : Profile) (mode : Mode) (args : Arguments) :
    ((difference mode args % 65536 : Nat) : ZMod profile.modulus) +
      ((readSecond mode args).toNat % 65536 : Nat) + ((readImmediate mode args).toNat % 65536 : Nat) -
      (args.first.toNat % 65536 : Nat) -
      65536 * (Arithmetic.borrowLow args.first.toNat (right mode args).toNat : Nat) = 0 := by
  have eqn := (Arithmetic.sub_limbs args.first.toNat (right mode args).toNat args.first.isLt
    (right mode args).isLt).1
  rw [← (right_limbs mode args).1] at eqn
  have cast := congrArg (fun n : Nat => (n : ZMod profile.modulus)) eqn
  push_cast at cast
  dsimp only [difference]
  linear_combination cast

theorem high_subtraction (profile : Profile) (mode : Mode) (args : Arguments) :
    ((difference mode args / 65536 : Nat) : ZMod profile.modulus) +
      ((readSecond mode args).toNat / 65536 : Nat) + ((readImmediate mode args).toNat / 65536 : Nat) +
      (Arithmetic.borrowLow args.first.toNat (right mode args).toNat : Nat) -
      (args.first.toNat / 65536 : Nat) -
      65536 * (Arithmetic.borrowHigh args.first.toNat (right mode args).toNat : Nat) = 0 := by
  have eqn := (Arithmetic.sub_limbs args.first.toNat (right mode args).toNat args.first.isLt
    (right mode args).isLt).2
  rw [← (right_limbs mode args).2] at eqn
  have cast := congrArg (fun n : Nat => (n : ZMod profile.modulus)) eqn
  push_cast at cast
  dsimp only [difference]
  linear_combination cast

theorem helper_boolean (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (i : Fin 5) :
    (raw mode s args (52 + i.val) : ZMod profile.modulus) *
      (raw mode s args (52 + i.val) - 1) = 0 := by
  have cast_bit (n : Nat) (small : n = 0 ∨ n = 1) :
      (n : ZMod profile.modulus) * ((n : ZMod profile.modulus) - 1) = 0 := by
    rcases small with rfl | rfl <;> simp
  fin_cases i
  · exact cast_bit _ (borrow_low_bit mode args)
  · exact cast_bit _ (borrow_high_bit mode args)
  · exact (s.valid profile).pcBoolean
  · simp [raw]
  · exact cast_bit _ (by have h := Nat.mod_lt ((s.pc + 4) % 65536 / 2) (by decide : 0 < 2); omega)

theorem frame_residual (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (i : Nat) (h85 : i ≠ 85) (h86 : i ≠ 86) :
    (Nop.residual profile i).eval (Verification.environment ((cleanFrame s).apply (raw mode s args))) =
      (Nop.residual profile i).eval (Verification.environment (s.frame.apply Nop.assignment)) := by
  simp only [Nop.residual, h85, h86, ↓reduceIte]
  split_ifs <;> rfl

theorem residual_zero (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) (i : Nat) :
    (residual profile i).eval (Verification.environment ((cleanFrame s).apply (raw mode s args))) = 0 := by
  unfold residual
  split_ifs with h12 h13 h16 h17 bits cleanup
  · subst i
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, raw]
    linear_combination low_subtraction profile mode args
  · subst i
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, raw]
    linear_combination high_subtraction profile mode args
  · subst i
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, cleanFrame, Parameters.frame, raw]
    have valid := (s.valid profile).pcLow
    dsimp only [Parameters.frame] at valid
    norm_num
    linear_combination valid
  · subst i
    dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply, cleanFrame, Parameters.frame, raw]
    have valid := (s.valid profile).pcHigh
    dsimp only [Parameters.frame] at valid
    norm_num
    linear_combination valid
  · have h := helper_boolean profile mode s args ⟨i - 110, by omega⟩
    have lower := bits.1
    have upper := bits.2
    interval_cases i
    all_goals dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply]
    all_goals linear_combination h
  · rfl
  · exact (frame_residual profile mode s args i (by tauto) (by tauto)).trans
      (Nop.residual_zero profile s.frame (s.valid profile) i)

theorem equation (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) (i : Fin 120) :
    ((Modular.FrameConstruction.equations profile)[i.val]?.getD (.const 0)).eval
      (Verification.environment (assignment profile mode s args)) = 0 := by
  have entry := List.all_eq_true.mp (checked profile) i.val (List.mem_range.mpr i.isLt)
  obtain ⟨scopes, identity⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨newScope, residualScope⟩ := Bool.and_eq_true_iff.mp scopes
  have equality := equal_sound identity (fun j : Fin 137 => (cleanFrame s).apply (raw mode s args) j.val)
  rw [Nop.polynomial_value _ _ newScope, Nop.polynomial_value _ _ residualScope,
    substitute_eval] at equality
  exact equality.trans (residual_zero profile mode s args i.val)

theorem equations (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile mode s args)) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hiBound : i < 120 := by simpa only [equations_length] using bound
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some, List.get_eq_getElem] using
    equation profile mode s args ⟨i, hiBound⟩

end Airbender.UnifiedReduced.Standard.Construction.Comparison
