module
public import Proven.Trace.Construction.WorkerClockTransport

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.GroupedClock
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

def assignment (start count time : Nat) (previous : Nat → Nat) (base : Nat → F) (i : Nat) : F :=
  if i = 1 then (time%524288 : Nat) else if i = 2 then (time/524288 : Nat) else
  if start ≤ i ∧ i < start+2*count then
    if (i-start)%2 = 0 then (previous ((i-start)/2)%524288 : Nat)
    else (previous ((i-start)/2)/524288 : Nat)
  else base i

def untouched (start count i : Nat) : Bool := decide (i ≠ 1 ∧ i ≠ 2 ∧ ¬(start ≤ i ∧ i < start+2*count))

theorem unchanged (start count time : Nat) (previous : Nat → Nat) (base : Nat → F) (i : Nat)
    (safe : untouched start count i = true) : assignment start count time previous base i = base i := by
  have h := of_decide_eq_true safe
  simp only [assignment,ite_eq_right h.1,ite_eq_right h.2.1,ite_eq_right h.2.2]

def expressionScope (start count : Nat) (e : Airbender.Expression F) : Bool :=
  (CleanExpression.inputs e).all (untouched start count)

theorem eval_frame (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (e : Airbender.Expression F) (scope : expressionScope start count e = true) :
    e.eval (Verification.environment (assignment start count time previous base)) =
      e.eval (Verification.environment base) := by
  apply NativeBridge.eval_congr
  intro i member
  exact unchanged start count time previous base i (List.all_eq_true.mp scope i member)

theorem previous_fields (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (j : Nat) (inside : j < count) (offset : 3 ≤ start) :
    assignment start count time previous base (start+2*j) = (previous j%524288 : Nat) ∧
    assignment start count time previous base (start+2*j+1) = (previous j/524288 : Nat) := by
  have d0 : (start+2*j-start)/2 = j := by omega
  have d1 : (start+2*j+1-start)/2 = j := by omega
  have m0 : (start+2*j-start)%2 = 0 := by omega
  have m1 : (start+2*j+1-start)%2 = 1 := by omega
  constructor
  all_goals unfold assignment
  all_goals rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  · rw [ite_eq_left m0,d0]
  · rw [ite_eq_right (by omega),d1]

/-- The grouped equations retain both timestamp limbs, including the carry
    represented by the difference of their high limbs. -/
theorem equation (previous time distance : Nat) (relation : previous+distance = time+2) :
    ((previous%524288 : Nat) : F) - ((time%524288 : Nat) : F) - 2 + (distance : F) -
      524288*(((time/524288 : Nat) : F)-((previous/524288 : Nat) : F)) = 0 := by
  have h := congrArg (fun n : Nat => (n : F)) relation
  have a := congrArg (fun n : Nat => (n : F)) (Nat.mod_add_div previous 524288)
  have b := congrArg (fun n : Nat => (n : F)) (Nat.mod_add_div time 524288)
  push_cast at h a b
  linear_combination h+a-b

theorem adjacent (previous time distance : Nat) (relation : previous+distance = time+2)
    (positive : 2 < distance) (small : distance < 524288) :
    time/524288 = previous/524288 ∨ time/524288 = previous/524288+1 := by
  have a := Nat.mod_add_div previous 524288
  have b := Nat.mod_add_div time 524288
  have al := Nat.mod_lt previous (by decide : 0 < 524288)
  have bl := Nat.mod_lt time (by decide : 0 < 524288)
  omega

theorem borrow_boolean (previous time distance : Nat) (relation : previous+distance = time+2)
    (positive : 2 < distance) (small : distance < 524288) :
    (((time/524288 : Nat) : F)-((previous/524288 : Nat) : F))*
      ((((time/524288 : Nat) : F)-((previous/524288 : Nat) : F))-1) = 0 := by
  rcases adjacent previous time distance relation positive small with same | next
  · rw [same]; ring
  · rw [next,Nat.cast_add,Nat.cast_one]; ring

theorem lookup_frame (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (q : Lookup F) (scope : q.entry.toList.all (expressionScope start count) = true)
    (holds : q.Contains (Verification.environment base)) :
    q.Contains (Verification.environment (assignment start count time previous base)) := by
  have fields : q.entry.map (Verification.environment (assignment start count time previous base)) =
      q.entry.map (Verification.environment base) := by
    apply Vector.ext
    intro i bound
    simp only [Vector.getElem_map]
    exact eval_frame start count time previous base _ (List.all_eq_true.mp scope _ (by simp))
  unfold Lookup.Contains at holds ⊢
  rw [fields]
  exact holds

end Airbender.Compiler.WorkerCompleteness.GroupedClock
