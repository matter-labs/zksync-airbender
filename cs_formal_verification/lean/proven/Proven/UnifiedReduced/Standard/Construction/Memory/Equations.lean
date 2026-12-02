module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Scalar

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem helper_boolean (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (args : Arguments) (i : Fin 3) :
    raw profile store rom args (52 + i.val) * (raw profile store rom args (52 + i.val) - 1) = 0 := by
  have cast_bit (n : Nat) (small : n = 0 ∨ n = 1) :
      (n : ZMod profile.modulus) * ((n : ZMod profile.modulus) - 1) = 0 := by
    rcases small with rfl | rfl <;> simp
  have carries := Control.addition_bits args.first.toNat args.immediate.toNat args.first.isLt args.immediate.isLt
  fin_cases i
  · exact cast_bit _ carries.1
  · exact cast_bit _ carries.2
  · exact cast_bit _ (rom_bit profile args)

theorem residual_zero (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments)
    (aligned : address args % 4 = 0) (writable : store = true → profile.romLimbs * 65536 ≤ address args) (i : Nat) :
    (residual profile store i).eval (Verification.environment (s.frame.apply (raw profile store rom args))) = 0 := by
  by_cases h30 : i = 30
  · subst i; exact low_equation profile store rom s args
  by_cases h31 : i = 31
  · subst i; exact high_equation profile store rom s args
  by_cases trap : i = 37 ∨ i = 38
  · simp only [residual, h30, h31, trap, ↓reduceIte]
    cases store
    · rfl
    · have zero := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (store_ram profile args (writable rfl))
      simpa only [Arithmetic.v, Expression.eval, Verification.environment, Frame.apply, raw, Nat.cast_zero, ↓reduceIte] using zero
  by_cases h40 : i = 40
  · subst i; exact copy_low profile store rom s args
  by_cases h41 : i = 41
  · subst i; exact copy_high profile store rom s args
  by_cases h42 : i = 42
  · subst i
    cases store
    · have eqn := address_equation profile false rom args aligned
      dsimp [residual, Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
        Verification.environment, Frame.apply]
      norm_num
      linear_combination eqn
    · rfl
  by_cases h43 : i = 43
  · subst i
    cases store
    · rfl
    · have eqn := address_equation profile true rom args aligned
      dsimp [residual, Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
        Verification.environment, Frame.apply]
      norm_num
      linear_combination eqn
  by_cases bits : 110 ≤ i ∧ i < 113
  · simp only [residual, h30, h31, trap, h40, h41, h42, h43, bits, ↓reduceIte]
    have h := helper_boolean profile store rom args ⟨i - 110, by omega⟩
    have lower := bits.1
    have upper := bits.2
    interval_cases i
    all_goals dsimp [Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
      Verification.environment, Frame.apply]
    all_goals linear_combination h
  by_cases h115 : i = 115
  · subst i
    cases store
    · have h := helper_boolean profile false rom args 2
      dsimp [residual, Arithmetic.sub, Arithmetic.add, Arithmetic.mul, Arithmetic.v, Expression.eval,
        Verification.environment, Frame.apply]
      linear_combination h
    · rfl
  simp only [residual, h30, h31, trap, h40, h41, h42, h43, bits, h115, ↓reduceIte]
  exact (Bytes.frame_residual profile s.frame (raw profile store rom args) i).trans
    (Nop.residual_zero profile s.frame (s.valid profile) i)

theorem equation (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments)
    (aligned : address args % 4 = 0) (writable : store = true → profile.romLimbs * 65536 ≤ address args) (i : Fin 120) :
    ((Modular.FrameConstruction.equations profile)[i.val]?.getD (.const 0)).eval
      (Verification.environment (assignment profile store rom s args)) = 0 := by
  have entry := List.all_eq_true.mp (checked profile store) i.val (List.mem_range.mpr i.isLt)
  obtain ⟨scopes, identity⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨newScope, residualScope⟩ := Bool.and_eq_true_iff.mp scopes
  have equality := equal_sound identity (fun j : Fin 137 => s.frame.apply (raw profile store rom args) j.val)
  rw [Nop.polynomial_value _ _ newScope, Nop.polynomial_value _ _ residualScope,
    substitute_eval] at equality
  exact equality.trans (residual_zero profile store rom s args aligned writable i.val)

theorem equations (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments)
    (aligned : address args % 4 = 0) (writable : store = true → profile.romLimbs * 65536 ≤ address args)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile store rom s args)) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hiBound : i < 120 := by simpa only [equations_length] using bound
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some, List.get_eq_getElem] using
    equation profile store rom s args aligned writable ⟨i, hiBound⟩

end Airbender.UnifiedReduced.Standard.Construction.Memory
