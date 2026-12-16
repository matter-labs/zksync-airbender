module
public import Proven.Trace.Construction.UnifiedNativeConstruction
public import Proven.Trace.Construction.FieldPathBuilder

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedBoundary
open Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- A successful supported CPU execution constructs every native premise from
    reset, address coverage and clock capacity, uniformly under shared challenges. -/
theorem complete {E : Type} [CommRing E] (challenges : NativeMemory.Challenges E)
    {initial : RV.State} {states : List RV.State} {after : RV.State} (reset : Reset initial)
    (execution : Execution RV.ROM_END initial states after)
    (supported : ∀ edge ∈ links initial states, CellRow.Supported cells edge.1)
    (fits : 4 + 4*states.length < 524288*524288) :
    ∃ native : UnifiedTrace babyBearModulus,
      Standard.NativeEvidence .babyBear native initial cells ∧ native.rows.length = states.length ∧
      native.terminal.word.toBitVec = after.pc ∧
      after.input = initial.input.drop (ExternalStream.count Machine.unifiedIsRead native.rows) ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ cells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  obtain ⟨rows,last,finalTime,path,length,final⟩ := FieldRow.build_path .babyBear cells cells_aligned register_mem
    states initial (CellInitial.initialImage initial) 4 execution.steps supported
    (CellInitial.consistent cells initial cells_aligned) (CellInitial.before initial) (by decide) fits
  rw [execution.endpoint] at path final
  have capacity : finalTime < 524288*524288 := by have span := path.length; omega
  let native := trace initial after last finalTime rows
  refine ⟨native,native_of_path challenges reset path capacity,length,?_,path.input_drop,?_⟩
  · exact FieldRow.boundary_word after.pc (Clock.encode finalTime)
  · intro sink member
    obtain ⟨cell,present,rfl⟩ := List.mem_map.mp member
    refine ⟨cell,present,rfl,?_⟩
    have word : (token (TimedMemory.nativeImage (p := babyBearModulus) last) cell).word.toBitVec = (last cell).2 := by
      simpa only [token,TimedMemory.nativeImage,MemoryToken.word,Nat.unpair_pair] using
        Word.ofBitVec_roundtrip (last cell).2
    rw [word]
    exact final cell present

end Airbender.Trace.Construction.UnifiedBoundary
