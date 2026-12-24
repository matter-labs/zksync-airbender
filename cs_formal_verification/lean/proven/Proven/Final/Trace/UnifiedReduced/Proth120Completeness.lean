module
public import Proven.UnifiedReduced.Proth120.PaddingConstruction
public import Proven.UnifiedReduced.Proth120.InlineBoundary
public import Proven.Trace.Construction.Proth120CompletenessWitness
import all Mathlib.Data.List.Sort
public import Proven.Trace.Construction.CellAdmissibility
public import Proven.Trace.Construction.CellCompleteness
public import Proven.Trace.Construction.ExecutionPrefix
public import Proven.Trace.Construction.CellCSRWitness

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120
open Trace Trace.Construction Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Construct all native premises from a successful execution in the public
    architectural domain, including its exact input-stream consumption. -/
theorem execution_completeness : ExecutionCompletenessClaim := by
  intro cells initial n after admissible run
  obtain ⟨states, path, length⟩ := execution_of_run run
  have supported : ∀ edge ∈ links initial states, CellRow.Supported cells edge.1 := by
    intro edge member
    obtain ⟨k, bound, prefixRun⟩ := path.prefix edge member
    obtain ⟨i, fetched, allowed⟩ := admissible.instructions k (by omega) edge.1 prefixRun
    obtain ⟨spec, instruction, covered⟩ := CellRow.instruction_allowed cells edge.1 i allowed
    exact ⟨spec, by rw [instruction]; exact fetched, covered⟩
  obtain ⟨base,image,nativeInputs,rowsLength,pc,stream,initialImage,terminalImage,values⟩ := CellRow.complete_with_images cells
    admissible.distinct admissible.aligned admissible.registers path supported (by rw [length]; exact admissible.capacity)
  let padding := 2 ^ importedLayout.traceLog - n
  let padded := pad base padding
  have paddedInputs : PaddedInputs padded initial cells := nativeInputs.padded.pad padding
  have fullLength : padded.rows.length = 2 ^ importedLayout.traceLog := by
    rw [pad_length,rowsLength,length]
    exact Nat.sub_add_cancel admissible.rows
  have activeBase : PaddingBoundary.active padded = base := (active_pad base padding).trans nativeInputs.active_eq
  obtain ⟨tops,increasing,upper,domain⟩ := admissible.windows
  have bounded (s : Fin 2) : tops[s] < 256 := by
    fin_cases s
    · exact lt_trans increasing upper
    · exact upper
  let extra := InlineTeardown.assignment image tops
  let physical := Inline.fill padded extra
  have physicalInputs : PaddedInputs physical initial cells := Inline.populate paddedInputs extra
  have windows : InlineBoundary physical tops := InlineBoundaryConstruction.boundary padded initial cells image tops
    bounded domain admissible.zero_ram fullLength initialImage terminalImage
  refine ⟨PaddingBoundary.active physical,physical,tops,physicalInputs.project,physicalInputs,increasing,upper,domain,windows,
    rfl,(Inline.length_fill padded extra).trans fullLength,?_,pc,?_,?_⟩
  · change (PaddingBoundary.active (Inline.fill padded extra)).rows.length = n
    rw [Inline.active_length_fill,activeBase,rowsLength,length]
  · change after.input = initial.input.drop (ExternalStream.count isRead (PaddingBoundary.active (Inline.fill padded extra)).rows)
    rw [Inline.reads_fill,activeBase]
    exact stream
  · intro sink member
    change sink ∈ base.terminalMemory at member
    rw [terminalImage] at member
    obtain ⟨cell,present,rfl⟩ := List.mem_map.mp member
    refine ⟨cell,present,rfl,?_⟩
    have word : (token image cell).word.toBitVec = (image cell).2 := by
      simpa only [token,MemoryToken.word,Nat.unpair_pair] using Word.ofBitVec_roundtrip (image cell).2
    rw [word]
    exact values cell present

/-- A supplied CSR input gives an inhabited execution domain, with a real step
    and a nonempty input stream. -/
theorem execution_completeness_satisfiable : ExecutionCompletenessSatisfiableClaim :=
  CompletenessWitness.satisfiable

end Airbender.UnifiedReduced.Proth120
