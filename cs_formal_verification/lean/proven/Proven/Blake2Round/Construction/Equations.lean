module
public import Proven.Blake2Round.Construction.Certificate

@[expose] public section
namespace Airbender.Blake2Round.Construction
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem equations_hold (x : RowInput) (valid : Valid x) :
    ∀ e ∈ equations, e.eval (Verification.environment (assignment x)) = 0 := by
  have original : ∀ e ∈ equations, e.eval (Verification.environment (seed x).assignment) = 0 := by
    intro e member
    obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
    exact NonVacuous.Blake2RoundSpan.asserts (p := babyBearModulus) valid.operands i bound
  intro e member
  rw [← List.take_append_drop 177 equations] at member
  rcases List.mem_append.mp member with first | last
  · exact WorkerClock.assertions_frame 632 43 x.invocation (predecessors x) (seed x).assignment
      (equations.take 177) assertion_scope (fun e member => original e (List.mem_of_mem_take member)) e first
  · rw [borrow_shapes] at last
    obtain ⟨j,inside,rfl⟩ := List.mem_map.mp last
    exact WorkerClock.borrow_assert 632 43 x.invocation (predecessors x) (seed x).assignment j
      (List.mem_range.mp inside) (by decide)

theorem core_lookups_hold (x : RowInput) (valid : Valid x) :
    ∀ q ∈ coreLookups, q.Contains (Verification.environment (assignment x)) := by
  intro q member
  have original : q.Contains (Verification.environment (seed x).assignment) := by
    obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
    exact NonVacuous.Blake2RoundSpan.lookups (p := babyBearModulus) rfl valid.operands i bound
  exact WorkerClock.lookup_frame 632 43 x.invocation (predecessors x) (seed x).assignment q
    (List.all_eq_true.mp core_lookup_scope q member) original

end Airbender.Blake2Round.Construction
