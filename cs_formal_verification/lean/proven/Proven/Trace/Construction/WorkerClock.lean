module
public import Proven.Trace.Construction.Clock
public import Proven.Compiler.NativeBridge
public import Proven.NonVacuous.ClockCompleteness

@[expose] public section
namespace Airbender.Trace.Construction.WorkerClock
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

local notation "F" => ZMod babyBearModulus

def assignment (start count time : Nat) (previous : Nat → Nat) (base : Nat → F) (i : Nat) : F :=
  if i = 1 then (time % 524288 : Nat)
  else if i = 2 then (time / 524288 : Nat)
  else if start ≤ i ∧ i < start+3*count then
    if (i-start) % 3 = 0 then (previous ((i-start)/3) % 524288 : Nat)
    else if (i-start) % 3 = 1 then (previous ((i-start)/3) / 524288 : Nat)
    else (Clock.borrow (previous ((i-start)/3)) (time+2) : Nat)
  else base i

def untouched (start count i : Nat) : Bool := decide (i ≠ 1 ∧ i ≠ 2 ∧ ¬(start ≤ i ∧ i < start+3*count))

theorem unchanged (start count time : Nat) (previous : Nat → Nat) (base : Nat → F) (i : Nat)
    (safe : untouched start count i = true) : assignment start count time previous base i = base i := by
  have checked := of_decide_eq_true safe
  simp only [assignment,ite_eq_right checked.1,ite_eq_right checked.2.1,ite_eq_right checked.2.2]

theorem invocation (start count time : Nat) (previous : Nat → Nat) (base : Nat → F) :
    assignment start count time previous base 1 = (time % 524288 : Nat) ∧
    assignment start count time previous base 2 = (time / 524288 : Nat) := by
  constructor <;> rfl

/-- Every predecessor limb and borrow is calculated from the actual schedule. -/
theorem previous_fields (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (j : Nat) (inside : j < count) (offset : 3 ≤ start) :
    assignment start count time previous base (start+3*j) = (previous j % 524288 : Nat) ∧
    assignment start count time previous base (start+3*j+1) = (previous j / 524288 : Nat) ∧
    assignment start count time previous base (start+3*j+2) = (Clock.borrow (previous j) (time+2) : Nat) := by
  have at0 : start+3*j-start = 3*j := by omega
  have at1 : start+3*j+1-start = 3*j+1 := by omega
  have at2 : start+3*j+2-start = 3*j+2 := by omega
  have div0 : (3*j)/3 = j := by omega
  have div1 : (3*j+1)/3 = j := by omega
  have div2 : (3*j+2)/3 = j := by omega
  have mod0 : (3*j)%3 = 0 := by omega
  have mod1 : (3*j+1)%3 = 1 := by omega
  have mod2 : (3*j+2)%3 = 2 := by omega
  refine ⟨?_,?_,?_⟩
  all_goals unfold assignment
  all_goals rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  · rw [at0,mod0,ite_eq_left rfl,div0]
  · rw [at1,mod1,ite_eq_right (by decide : (1:Nat) ≠ 0),ite_eq_left rfl,div1]
  · rw [at2,mod2,ite_eq_right (by decide : (2:Nat) ≠ 0),ite_eq_right (by decide : (2:Nat) ≠ 1),div2]

/-- No worker write crosses a low-limb boundary at its in-cycle tick. -/
theorem no_carry (time : Nat) (aligned : time % 4 = 1) :
    (time+2)%524288 = time%524288+2 ∧ (time+2)/524288 = time/524288 := by
  have low := Nat.mod_lt time (by decide : 0 < 524288)
  have alignedLow : time%524288%4 = 1 := by omega
  have original := Nat.mod_add_div time 524288
  have next := Nat.mod_add_div (time+2) 524288
  have nextLow := Nat.mod_lt (time+2) (by decide : 0 < 524288)
  omega

/-- The two actual comparison queries hold over the full two-limb clock domain. -/
theorem port_clocks (start count time : Nat) (previous : Nat → Nat) (base : Nat → F)
    (j : Nat) (inside : j < count) (offset : 3 ≤ start)
    (aligned : time%4 = 1) (fits : time+2 < 524288*524288) (earlier : previous j < time+2) :
    (Trace.timestampLookup (Delegation.Proofs.clockLower (start+3*j) (start+3*j+2))).Contains
      (Verification.environment (assignment start count time previous base)) ∧
    (Trace.timestampLookup (Delegation.Proofs.clockUpper (start+3*j+1) (start+3*j+2))).Contains
      (Verification.environment (assignment start count time previous base)) := by
  have fields := previous_fields start count time previous base j inside offset
  have head := invocation start count time previous base
  have equations := Clock.comparison_equations (p := babyBearModulus) (previous j) (time+2) earlier fits
  have bounds := Clock.comparison_bounds (previous j) (time+2) earlier fits
  rw [(no_carry time aligned).1,(no_carry time aligned).2] at equations
  push_cast at equations
  constructor
  · apply NonVacuous.range_of_eval (n := Clock.lowDifference (previous j) (time+2)) ?_ bounds.1 (by decide)
    dsimp only [Delegation.Proofs.clockLower,Templates.sumFrom,List.foldl,Expression.eval,Verification.environment]
    rw [fields.1,fields.2.2,head.1]
    push_cast
    linear_combination equations.1
  · apply NonVacuous.range_of_eval (n := Clock.highDifference (previous j) (time+2)) ?_ bounds.2 (by decide)
    dsimp only [Delegation.Proofs.clockUpper,Templates.sumFrom,List.foldl,Expression.eval,Verification.environment]
    rw [fields.2.1,fields.2.2,head.2]
    push_cast
    linear_combination equations.2

end Airbender.Trace.Construction.WorkerClock
