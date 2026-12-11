module
public import Proven.Trace.Construction.Execution

@[expose] public section
namespace Airbender.Trace.Construction
set_option warningAsError true

/-- Every pre-state in the constructed path is an actual finite run prefix. -/
theorem Execution.prefix {romEnd initial states after} (path : Execution romEnd initial states after) :
    ∀ edge ∈ links initial states, ∃ k < states.length, RV.runAt romEnd k initial = some edge.1 := by
  induction path with
  | nil => intro edge member; cases member
  | @snoc states before after past step ih =>
    intro edge member
    rw [links_append, past.endpoint] at member
    rcases List.mem_append.mp member with earlier | last
    · obtain ⟨k, bound, run⟩ := ih edge earlier
      exact ⟨k, by simp only [List.length_append, List.length_singleton]; omega, run⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨states.length, by simp, run_of_execution past⟩

end Airbender.Trace.Construction
