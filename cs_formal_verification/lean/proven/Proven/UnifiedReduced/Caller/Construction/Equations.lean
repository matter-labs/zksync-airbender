module
public import Proven.UnifiedReduced.Caller.Construction.Certificate

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Standard Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem symbols_value {p : Nat} [Fact p.Prime] (frame : Frame (ZMod p)) (i : Fin 137) :
    (symbols i.val).eval (Verification.environment (frame.apply assignment)) =
      frame.apply assignment i.val := by
  fin_cases i <;> rfl

theorem residual_zero (profile : Profile) (frame : Frame (ZMod profile.modulus))
    (valid : frame.Valid profile) (virtual : frame.previous 1 = (0,0)) (i : Nat) :
    (residual profile i).eval (Verification.environment (frame.apply assignment)) = 0 := by
  unfold residual
  split_ifs
  all_goals simp only [Expression.eval, Verification.environment, Frame.apply]
  · rw [virtual]
  · rw [virtual]
  · linear_combination valid.pcLow
  · linear_combination valid.pcHigh
  · linear_combination valid.clockBoolean
  · linear_combination valid.clockHigh
  · linear_combination valid.pcBoolean
  · linear_combination valid.borrowBoolean 0
  · linear_combination valid.borrowBoolean 1
  · linear_combination valid.borrowBoolean 2

theorem polynomial_value {p : Nat} [Fact p.Prime] (e : Expression (ZMod p))
    (bank : Nat → ZMod p) (scope : (CleanExpression.inputs e).all (fun i => decide (i < 137)) = true) :
    evaluate (fun i : Fin 137 => bank i.val) (CleanExpression.polynomial slot e) =
      e.eval (Verification.environment bank) := by
  apply CleanExpression.polynomial_value
  intro i hi
  have bound := of_decide_eq_true (List.all_eq_true.mp scope i hi)
  simp only [slot, Fin.val_ofNat, Nat.mod_eq_of_lt bound, Verification.environment]

theorem interpreted {p : Nat} [Fact p.Prime] (frame : Frame (ZMod p)) (e : Expression (ZMod p))
    (scope : ∀ i ∈ CleanExpression.inputs e, i < 137) :
    (substitute symbols e).eval (Verification.environment (frame.apply assignment)) =
      e.eval (Verification.environment (frame.apply assignment)) := by
  rw [substitute_eval]
  exact Modular.FrameConstruction.eval_congr e _ _
    (fun i hi => symbols_value frame ⟨i, scope i hi⟩)

theorem equation (frame : Frame (ZMod Profile.babyBear.modulus))
    (valid : frame.Valid .babyBear) (virtual : frame.previous 1 = (0,0)) (i : Fin 120) :
    ((Modular.FrameConstruction.equations .babyBear)[i.val]?.getD (.const 0)).eval
      (Verification.environment (frame.apply assignment)) = 0 := by
  have entry := List.all_eq_true.mp (checked) i.val (List.mem_range.mpr i.isLt)
  obtain ⟨abc, identity⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨ab, residualScope⟩ := Bool.and_eq_true_iff.mp abc
  obtain ⟨originalScope, newScope⟩ := Bool.and_eq_true_iff.mp ab
  have equality := equal_sound identity (fun j : Fin 137 => frame.apply assignment j.val)
  rw [polynomial_value _ _ newScope, polynomial_value _ _ residualScope,
    interpreted frame _ (fun j hj => of_decide_eq_true
      (List.all_eq_true.mp originalScope j hj))] at equality
  exact equality.trans (residual_zero .babyBear frame valid virtual i.val)

theorem equations (frame : Frame (ZMod Profile.babyBear.modulus))
    (valid : frame.Valid .babyBear) (virtual : frame.previous 1 = (0,0)) (setup : Table (ZMod Profile.babyBear.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints .babyBear setup),
      e.eval (Verification.environment (frame.apply assignment)) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hi : i < 120 := bound
  have result := equation frame valid virtual ⟨i,hi⟩
  change (((Modular.FrameConstruction.equations .babyBear)[i]?.getD (.const 0)).eval
    (Verification.environment (frame.apply assignment))) = 0 at result
  rw [List.getElem?_eq_getElem (l := Modular.FrameConstruction.equations .babyBear) bound,Option.getD_some] at result
  exact result

end Airbender.UnifiedReduced.Caller.Construction
