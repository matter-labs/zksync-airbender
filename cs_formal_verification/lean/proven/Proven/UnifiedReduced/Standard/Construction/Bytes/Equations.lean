module
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Certificate
public import Proven.UnifiedReduced.Standard.Construction.Nop.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Bytes
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Every residual apart from the two byte-assembly equations is a common
    PC/clock/borrow law, independent of the byte-operation data. -/
theorem frame_residual (profile : Profile) (frame : Frame (ZMod profile.modulus))
    (base : Nat → ZMod profile.modulus) (i : Nat) :
    (Nop.residual profile i).eval (Verification.environment (frame.apply base)) =
      (Nop.residual profile i).eval (Verification.environment (frame.apply Nop.assignment)) := by
  unfold Nop.residual
  split_ifs <;> rfl

theorem residual_zero (profile : Profile) (binary : Bool) (frame : Frame (ZMod profile.modulus))
    (base : Nat → ZMod profile.modulus) (valid : frame.Valid profile)
    (lo : (low binary).eval (Verification.environment (frame.apply base)) = base 50)
    (hi : (high binary).eval (Verification.environment (frame.apply base)) = base 51) (i : Nat) :
    (residual profile binary i).eval (Verification.environment (frame.apply base)) = 0 := by
  by_cases first : i = 24
  · subst i
    simp only [residual, ↓reduceIte]
    change (low binary).eval (Verification.environment (frame.apply base)) + (-1) * base 50 = 0
    rw [lo]
    ring
  by_cases second : i = 25
  · subst i
    simp only [residual, Nat.reduceEqDiff, ↓reduceIte]
    change (high binary).eval (Verification.environment (frame.apply base)) + (-1) * base 51 = 0
    rw [hi]
    ring
  simp only [residual, first, second, ↓reduceIte]
  exact (frame_residual profile frame base i).trans (Nop.residual_zero profile frame valid i)

/-- Kernel-checked substitution reduces every scalar assertion in both native
    captures to the byte output assembly and the shared frame laws. -/
theorem equation (profile : Profile) (binary : Bool) (frame : Frame (ZMod profile.modulus))
    (base : Nat → ZMod profile.modulus) (valid : frame.Valid profile)
    (lo : (low binary).eval (Verification.environment (frame.apply base)) = base 50)
    (hi : (high binary).eval (Verification.environment (frame.apply base)) = base 51) (i : Fin 120) :
    ((Modular.FrameConstruction.equations profile)[i.val]?.getD (.const 0)).eval
      (Verification.environment (materialize profile binary (frame.apply base))) = 0 := by
  have entry := List.all_eq_true.mp (checked profile binary) i.val (List.mem_range.mpr i.isLt)
  obtain ⟨scopes, identity⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨newScope, residualScope⟩ := Bool.and_eq_true_iff.mp scopes
  have equality := equal_sound identity (fun j : Fin 137 => frame.apply base j.val)
  rw [Nop.polynomial_value _ _ newScope, Nop.polynomial_value _ _ residualScope,
    substitute_eval] at equality
  exact equality.trans (residual_zero profile binary frame base valid lo hi i.val)

theorem equations (profile : Profile) (binary : Bool) (frame : Frame (ZMod profile.modulus))
    (base : Nat → ZMod profile.modulus) (valid : frame.Valid profile)
    (lo : (low binary).eval (Verification.environment (frame.apply base)) = base 50)
    (hi : (high binary).eval (Verification.environment (frame.apply base)) = base 51)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (materialize profile binary (frame.apply base))) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hiBound : i < 120 := by simpa only [equations_length] using bound
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some, List.get_eq_getElem] using
    equation profile binary frame base valid lo hi ⟨i, hiBound⟩

end Airbender.UnifiedReduced.Standard.Construction.Bytes
