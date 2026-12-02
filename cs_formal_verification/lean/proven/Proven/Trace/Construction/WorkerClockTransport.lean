module
public import Proven.Trace.Construction.WorkerClock

@[expose] public section
namespace Airbender.Trace.Construction.WorkerClock
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

def expressionScope (start count : Nat) (e : Expression F) : Bool :=
  (Compiler.CleanExpression.inputs e).all (untouched start count)

def lookupScope (start count : Nat) (q : Lookup F) : Bool :=
  q.entry.toList.all (expressionScope start count)

theorem eval_frame (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (e : Expression F) (scope : expressionScope start count e = true) :
    e.eval (Verification.environment (assignment start count time previous base)) =
      e.eval (Verification.environment base) := by
  apply Compiler.NativeBridge.eval_congr
  intro i member
  exact unchanged start count time previous base i (List.all_eq_true.mp scope i member)

theorem assertions_frame (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (expressions : List (Expression F)) (checked : expressions.all (expressionScope start count) = true)
    (holds : ∀ e ∈ expressions, e.eval (Verification.environment base) = 0) :
    ∀ e ∈ expressions, e.eval (Verification.environment (assignment start count time previous base)) = 0 := by
  intro e member
  rw [eval_frame start count time previous base e (List.all_eq_true.mp checked e member)]
  exact holds e member

theorem lookup_frame (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (q : Lookup F) (scope : lookupScope start count q = true)
    (holds : q.Contains (Verification.environment base)) :
    q.Contains (Verification.environment (assignment start count time previous base)) := by
  have fields : q.entry.map (Verification.environment (assignment start count time previous base)) =
      q.entry.map (Verification.environment base) := by
    apply Vector.ext
    intro i bound
    simp only [Vector.getElem_map]
    apply eval_frame
    exact List.all_eq_true.mp scope _ (by simp)
  unfold Lookup.Contains at holds ⊢
  rw [fields]
  exact holds

/-- Every constructed borrow satisfies the actual Boolean assertion. -/
theorem borrow_assert (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (j : Nat) (inside : j < count) (offset : 3 ≤ start) :
    (Templates.flag (start+3*j+2) : Expression F).eval
      (Verification.environment (assignment start count time previous base)) = 0 := by
  apply NonVacuous.flag_eval (previous_fields start count time previous base j inside offset).2.2
  rcases Clock.borrow_boolean (previous j) (time+2) with same | same <;> omega

end Airbender.Trace.Construction.WorkerClock
