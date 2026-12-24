module
import all Mathlib.Data.List.Sort
public import Proven.Blake2G.Construction.Equations

@[expose] public section
namespace Airbender.Blake2G.Construction
open Trace.Construction NonVacuous
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem timestamps (x : RowInput) (valid : Valid x) :
    ∀ i (h : i < clockLookups.length),
      (clockLookups.get ⟨i,h⟩).Contains (Verification.environment (assignment x)) := by
  have ports (j : Fin 9) := WorkerClock.port_clocks 83 9 x.invocation (predecessors x) (seed x).assignment
    j.val j.isLt (by decide) valid.aligned valid.capacity
    (by
      have same : Fin.ofNat 9 j.val = j := by apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
      simpa only [predecessors,same] using valid.previous j)
  intro i bound
  have size : i < 21 := bound
  interval_cases i <;> dsimp only [clockLookups] <;> op_index
  · have low := Nat.mod_lt x.invocation (by decide : 0 < 524288)
    have aligned : x.invocation%524288%4 = 1 := by have step := valid.aligned; omega
    refine range_of_eval (n := x.invocation%524288/4) ?_ (by simp only [Trace.timestampBase]; omega) (by decide)
    dsimp only [Expression.eval,Verification.environment]
    have head : assignment x 1 = (x.invocation%524288 : Nat) :=
      (WorkerClock.invocation 83 9 x.invocation (predecessors x) (seed x).assignment).1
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
  · exact WorkerClock.lookup_frame 83 9 x.invocation (predecessors x) (seed x).assignment _
      (by kernel_rfl) (NonVacuous.Blake2GSpan.timestamps (p := babyBearModulus) (seed x) valid.operands rfl 19 (by decide))
  · exact WorkerClock.lookup_frame 83 9 x.invocation (predecessors x) (seed x).assignment _
      (by kernel_rfl) (NonVacuous.Blake2GSpan.timestamps (p := babyBearModulus) (seed x) valid.operands rfl 20 (by decide))

end Airbender.Blake2G.Construction
