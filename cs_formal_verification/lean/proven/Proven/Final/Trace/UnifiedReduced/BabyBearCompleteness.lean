module
public import Proven.Trace.Construction.UnifiedMixedAdmissibility
public import Proven.Trace.Construction.UnifiedMixedCompleteness
public import Proven.Trace.Construction.ExecutionPrefix
public import Proven.Trace.Construction.UnifiedMixedWitness

@[expose] public section
namespace Airbender.UnifiedReduced.BabyBear
open Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Every native premise is constructed from successful architectural execution
    and the public ABI/address/capacity domain. Challenges remain arbitrary. -/
theorem execution_completeness : ExecutionCompletenessClaim := by
  intro textWords initial n after admissible run
  obtain ⟨states,path,length⟩ := execution_of_run run
  have supported : ∀ edge ∈ links initial states, UnifiedCycle.Supported UnifiedBoundary.cells edge.1 := by
    intro edge member
    obtain ⟨k,bound,prefixRun⟩ := path.prefix edge member
    obtain ⟨instruction,fetched,allowed⟩ := admissible.instructions k (by omega) edge.1 prefixRun
    obtain ⟨spec,same,covered⟩ := UnifiedMixedAdmissibility.instruction_allowed edge.1 instruction allowed
    exact ⟨spec,by rw [same]; exact fetched,covered⟩
  have reset : UnifiedBoundary.Reset initial :=
    ⟨admissible.reset.pc,admissible.reset.registers,admissible.reset.memory⟩
  have fetchedText : ∀ edge ∈ links initial states, edge.1.pc.toNat < 4*textWords := by
    intro edge member
    obtain ⟨k,bound,prefixRun⟩ := path.prefix edge member
    exact admissible.fetchedText k (by omega) edge.1 prefixRun
  obtain ⟨native,main,soundness,binding,extended,rowsLength,pc,stream,memory⟩ := UnifiedMixedBoundary.complete textWords reset path supported
    (by rw [length]; exact admissible.capacity) admissible.textCapacity fetchedText
  exact ⟨native,main,soundness,binding,extended,rowsLength.trans length,pc,stream,memory⟩


/-- A separate successful run includes a real bigint call and a supplied input. -/
theorem execution_completeness_satisfiable : ExecutionCompletenessSatisfiableClaim :=
  UnifiedMixedWitness.satisfiable

end Airbender.UnifiedReduced.BabyBear
