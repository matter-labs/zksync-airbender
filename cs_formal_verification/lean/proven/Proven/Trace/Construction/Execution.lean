module
public import Proven.Trace.Construction.State
public import Human.Helpers.UnifiedReduced.MemoryMap

@[expose] public section
namespace Airbender.Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Architectural execution data, independent of circuit rows and their constraints. -/
inductive Execution (romEnd : Nat) (initial : RV.State) : List RV.State → RV.State → Prop where
  | nil : Execution romEnd initial [] initial
  | snoc {states before after}
      (past : Execution romEnd initial states before)
      (step : RV.stepAt romEnd before = some after) :
      Execution romEnd initial (states ++ [after]) after

theorem Execution.endpoint {romEnd initial states after} (path : Execution romEnd initial states after) :
    endpoint initial states = after := by
  induction path with
  | nil => rfl
  | snoc past step ih => simp [endpoint_append, Construction.endpoint]

theorem Execution.steps {romEnd initial states after} (path : Execution romEnd initial states after) :
    ∀ edge ∈ links initial states, RV.stepAt romEnd edge.1 = some edge.2 := by
  induction path with
  | nil => intro edge member; cases member
  | @snoc states before after past step ih =>
    intro edge member
    rw [links_append, past.endpoint] at member
    rcases List.mem_append.mp member with member | member
    · exact ih edge member
    · obtain rfl := List.mem_singleton.mp member
      exact step

/-- Materialize the complete architectural path from a successful run. This retains
    the requested step count, even when states repeat. -/
theorem execution_of_run {romEnd initial n after} (result : RV.runAt romEnd n initial = some after) :
    ∃ states, Execution romEnd initial states after ∧ states.length = n := by
  induction n generalizing after with
  | zero =>
    obtain rfl := Option.some.inj result
    exact ⟨[], .nil, rfl⟩
  | succ n ih =>
    change (RV.runAt romEnd n initial).bind (RV.stepAt romEnd) = some after at result
    cases prior : RV.runAt romEnd n initial with
    | none => simp [prior] at result
    | some before =>
      obtain ⟨states, path, length⟩ := ih prior
      exact ⟨states ++ [after], .snoc path (by simpa [prior] using result), by simp [length]⟩

theorem run_of_execution {romEnd initial states after} (path : Execution romEnd initial states after) :
    RV.runAt romEnd states.length initial = some after := by
  induction path with
  | nil => rfl
  | snoc past step ih => simpa [List.length_append, RV.runAt, ih] using step

theorem execution_fetch_bounds {romEnd initial states after} (path : Execution romEnd initial states after) :
    ∀ edge ∈ links initial states, edge.1.pc.toNat % 4 = 0 ∧ edge.1.pc.toNat + 4 ≤ romEnd := by
  intro edge member
  have step := path.steps edge member
  unfold RV.stepAt at step
  split at step
  · assumption
  · cases step

end Airbender.Trace.Construction
