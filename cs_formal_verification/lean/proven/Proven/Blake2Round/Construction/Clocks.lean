module
import all Mathlib.Data.List.Sort
public import Proven.Blake2Round.Construction.Equations

@[expose] public section
namespace Airbender.Blake2Round.Construction
open Trace.Construction NonVacuous
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem timestamps (x : RowInput) (valid : Valid x) :
    ∀ i (h : i < clockLookups.length),
      (clockLookups.get ⟨i,h⟩).Contains (Verification.environment (assignment x)) := by
  have ports (j : Fin 43) := WorkerClock.port_clocks 632 43 x.invocation (predecessors x) (seed x).assignment
    j.val j.isLt (by decide) valid.aligned valid.capacity
    (by simpa only [predecessors] using valid.previous j.val j.isLt)
  intro i bound
  have size : i < 89 := bound
  interval_cases i <;> dsimp only [clockLookups] <;> op_index
  · have low := Nat.mod_lt x.invocation (by decide : 0 < 524288)
    have aligned : x.invocation%524288%4 = 1 := by have step := valid.aligned; omega
    refine range_of_eval (n := x.invocation%524288/4) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    dsimp only [Expression.eval,Verification.environment]
    have head : assignment x 1 = (x.invocation%524288 : Nat) :=
      (WorkerClock.invocation 632 43 x.invocation (predecessors x) (seed x).assignment).1
    have active : assignment x 0 = 1 := rfl
    rw [head,active]
    have identity := congrArg (Nat.cast : Nat → ZMod babyBearModulus)
      (show x.invocation%524288 = 1+4*(x.invocation%524288/4) by omega)
    push_cast at identity ⊢
    linear_combination (norm := ring_nf) (1509949441 : ZMod babyBearModulus) * identity
    have zero : (2013265921 : ZMod babyBearModulus) = 0 := by kernel_rfl
    have triple : (6039797763 : ZMod babyBearModulus) = 0 := by kernel_rfl
    rw [zero,triple]
    ring
  · exact (ports 0).1
  · exact (ports 0).2
  · exact (ports 1).1
  · exact (ports 1).2
  · exact (ports 2).1
  · exact (ports 2).2
  · exact (ports 3).1
  · exact (ports 3).2
  · exact (ports 4).1
  · exact (ports 4).2
  · exact (ports 5).1
  · exact (ports 5).2
  · exact (ports 6).1
  · exact (ports 6).2
  · exact (ports 7).1
  · exact (ports 7).2
  · exact (ports 8).1
  · exact (ports 8).2
  · exact (ports 9).1
  · exact (ports 9).2
  · exact (ports 10).1
  · exact (ports 10).2
  · exact (ports 11).1
  · exact (ports 11).2
  · exact (ports 12).1
  · exact (ports 12).2
  · exact (ports 13).1
  · exact (ports 13).2
  · exact (ports 14).1
  · exact (ports 14).2
  · exact (ports 15).1
  · exact (ports 15).2
  · exact (ports 16).1
  · exact (ports 16).2
  · exact (ports 17).1
  · exact (ports 17).2
  · exact (ports 18).1
  · exact (ports 18).2
  · exact (ports 19).1
  · exact (ports 19).2
  · exact (ports 20).1
  · exact (ports 20).2
  · exact (ports 21).1
  · exact (ports 21).2
  · exact (ports 22).1
  · exact (ports 22).2
  · exact (ports 23).1
  · exact (ports 23).2
  · exact (ports 24).1
  · exact (ports 24).2
  · exact (ports 25).1
  · exact (ports 25).2
  · exact (ports 26).1
  · exact (ports 26).2
  · exact (ports 27).1
  · exact (ports 27).2
  · exact (ports 28).1
  · exact (ports 28).2
  · exact (ports 29).1
  · exact (ports 29).2
  · exact (ports 30).1
  · exact (ports 30).2
  · exact (ports 31).1
  · exact (ports 31).2
  · exact (ports 32).1
  · exact (ports 32).2
  · exact (ports 33).1
  · exact (ports 33).2
  · exact (ports 34).1
  · exact (ports 34).2
  · exact (ports 35).1
  · exact (ports 35).2
  · exact (ports 36).1
  · exact (ports 36).2
  · exact (ports 37).1
  · exact (ports 37).2
  · exact (ports 38).1
  · exact (ports 38).2
  · exact (ports 39).1
  · exact (ports 39).2
  · exact (ports 40).1
  · exact (ports 40).2
  · exact (ports 41).1
  · exact (ports 41).2
  · exact (ports 42).1
  · exact (ports 42).2
  · exact WorkerClock.lookup_frame 632 43 x.invocation (predecessors x) (seed x).assignment _
      (by kernel_rfl) (NonVacuous.Blake2RoundSpan.timestamps (p := babyBearModulus) rfl valid.operands 87 (by decide))
  · exact WorkerClock.lookup_frame 632 43 x.invocation (predecessors x) (seed x).assignment _
      (by kernel_rfl) (NonVacuous.Blake2RoundSpan.timestamps (p := babyBearModulus) rfl valid.operands 88 (by decide))

end Airbender.Blake2Round.Construction
