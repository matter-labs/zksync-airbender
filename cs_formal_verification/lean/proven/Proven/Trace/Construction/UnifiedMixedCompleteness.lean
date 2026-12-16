module
public import Proven.Trace.Construction.UnifiedMixedNative
public import Proven.Trace.Construction.UnifiedCycleBuilder
public import Proven.Trace.Construction.CanonicalProgram

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedMixedBoundary
open Arithmetic Compiler UnifiedReduced UnifiedBoundary
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- A successful supported CPU execution constructs every native premise from
    reset, address coverage and clock capacity, uniformly under shared challenges. -/
theorem complete (textWords : Nat)
    {initial : RV.State} {states : List RV.State} {after : RV.State} (reset : Reset initial)
    (execution : Execution RV.ROM_END initial states after)
    (supported : ∀ edge ∈ links initial states, UnifiedCycle.Supported cells edge.1)
    (fits : 4 + 4*states.length < 524288*524288)
    (textCapacity : textWords ≤ NativePublicSetup.decoderCapacity)
    (fetchedText : ∀ edge ∈ links initial states, edge.1.pc.toNat < 4*textWords) :
    ∃ native : UnifiedTrace babyBearModulus,
      ∃ main : BabyBear.NativeTraceCommitment native initial cells,
      ∃ soundness : BabyBear.NativeSoundnessCommitment native initial cells,
      main.program = CanonicalProgram.program initial textWords ∧
      (∀ (E : Type) [CommRing E] (challenges : NativeMemory.Challenges E),
        main.Extends challenges ∧ soundness.toNativeTraceCommitment.Extends challenges) ∧
      native.rows.length = states.length ∧
      native.terminal.word.toBitVec = after.pc ∧
      after.input = initial.input.drop (ExternalStream.count Machine.unifiedIsRead native.rows) ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ cells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  obtain ⟨rows,workers,last,finalTime,path,length,final,pcs⟩ := UnifiedCycle.build_path cells cells_aligned register_mem
    states initial (CellInitial.initialImage initial) 4 execution.steps supported
    (CellInitial.consistent cells initial cells_aligned) (CellInitial.before initial) (by decide) fits
  rw [execution.endpoint] at path final
  have capacity : finalTime < 524288*524288 := by have span := path.length; omega
  let native := trace initial after last finalTime rows
  have covered : ∀ row ∈ rows, row.start.word.toBitVec ∈ CanonicalProgram.addresses textWords := by
    intro row member
    have present : row.start.word.toBitVec ∈ rows.map (fun row => row.start.word.toBitVec) := List.mem_map.mpr ⟨row,member,rfl⟩
    rw [pcs] at present
    obtain ⟨edge,inside,same⟩ := List.mem_map.mp present
    apply CanonicalProgram.address_mem
    · rw [← same]
      exact fetchedText edge inside
    · exact (path.fetch_bounds row member).2
  obtain ⟨main,binding,extended⟩ := commitment_of_path reset path capacity (CanonicalProgram.addresses textWords)
    (CanonicalProgram.program initial textWords) (CanonicalProgram.image initial textWords)
    (CanonicalProgram.bound initial textWords textCapacity) covered
  obtain ⟨soundness,compatible⟩ := soundness_commitment_of_path reset path capacity
  refine ⟨native,main,soundness,binding,?_,length,?_,path.input_drop,?_⟩
  · intro E _ challenges
    exact ⟨extended E challenges,compatible E challenges⟩
  · exact FieldRow.boundary_word after.pc (Clock.encode finalTime)
  · intro sink member
    obtain ⟨cell,present,rfl⟩ := List.mem_map.mp member
    refine ⟨cell,present,rfl,?_⟩
    have word : (token (TimedMemory.nativeImage (p := babyBearModulus) last) cell).word.toBitVec = (last cell).2 := by
      simpa only [token,TimedMemory.nativeImage,MemoryToken.word,Nat.unpair_pair] using
        Word.ofBitVec_roundtrip (last cell).2
    rw [word]
    exact final cell present

end Airbender.Trace.Construction.UnifiedMixedBoundary
