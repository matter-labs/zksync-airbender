module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Interpretation
public import Proven.UnifiedReduced.Modular.FrameConstruction.BabyBear
public import Proven.UnifiedReduced.Modular.FrameConstruction.Proth120

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open Compiler AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem eval_congr [Field F] (e : Expression F) (left right : Environment F)
    (same : ∀ i ∈ CleanExpression.inputs e, left.get i = right.get i) :
    e.eval left = e.eval right := by
  induction e with
  | var v => exact same v.index List.mem_cons_self
  | const c => rfl
  | add a b ia ib =>
    exact congrArg₂ (· + ·) (ia (fun i hi => same i (List.mem_append_left _ hi)))
      (ib (fun i hi => same i (List.mem_append_right _ hi)))
  | mul a b ia ib =>
    exact congrArg₂ (· * ·) (ia (fun i hi => same i (List.mem_append_left _ hi)))
      (ib (fun i hi => same i (List.mem_append_right _ hi)))

private theorem polynomial_value {p : Nat} [Fact p.Prime] (e : Expression (ZMod p))
    (bank : Nat → ZMod p) (scope : (CleanExpression.inputs e).all (fun i => decide (i < 274)) = true) :
    evaluate (fun i : Fin 274 => bank i.val) (CleanExpression.polynomial slot e) =
      e.eval (Verification.environment bank) := by
  apply CleanExpression.polynomial_value
  intro i hi
  have bound := of_decide_eq_true (List.all_eq_true.mp scope i hi)
  simp only [slot, Fin.val_ofNat, Nat.mod_eq_of_lt bound, Verification.environment]

/-- Turn a checked symbolic polynomial identity into equality for the concrete frame. -/
theorem transport {p : Nat} [Fact p.Prime] (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod p)) (e : Expression (ZMod p))
    (scope : ∀ i ∈ CleanExpression.inputs e, i < 137)
    (checked :
      (CleanExpression.inputs (substitute (symbolicFrame op) e)).all (fun j => decide (j < 274)) &&
      (CleanExpression.inputs (substitute (symbolicBase op) e)).all (fun j => decide (j < 274)) &&
      equal (CleanExpression.polynomial slot (substitute (symbolicFrame op) e))
        (CleanExpression.polynomial slot (substitute (symbolicBase op) e)) = true) :
    e.eval (Verification.environment (frame.apply (Construction.assignment op a b old))) =
      e.eval (Verification.environment (Construction.assignment op a b old)) := by
  obtain ⟨bounds, identity⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨leftBound, rightBound⟩ := Bool.and_eq_true_iff.mp bounds
  let bank := valuation frame (Construction.assignment op a b old)
  have equality := equal_sound identity (fun i : Fin 274 => bank i.val)
  rw [polynomial_value _ bank leftBound, polynomial_value _ bank rightBound,
    substitute_eval, substitute_eval] at equality
  have left := eval_congr e
    {Verification.environment bank with get := (fun i =>
      (symbolicFrame op i).eval (Verification.environment bank))}
    (Verification.environment (frame.apply (Construction.assignment op a b old)))
    (fun i hi => symbolicFrame_value op a b old frame ⟨i, scope i hi⟩)
  have right := eval_congr e
    {Verification.environment bank with get := (fun i =>
      (symbolicBase op i).eval (Verification.environment bank))}
    (Verification.environment (Construction.assignment op a b old))
    (fun i hi => symbolicBase_value op a b old frame ⟨i, scope i hi⟩)
  exact left.symm.trans (equality.trans right)

end Airbender.UnifiedReduced.Modular.FrameConstruction
