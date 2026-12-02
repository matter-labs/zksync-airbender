module
public import Proven.Trace.Construction.FieldAgreement
public import Proven.Trace.Construction.CellState
public import Proven.UnifiedReduced.Modular.FrameConstruction.Completeness
public import Proven.Trace.Construction.ProgramImage
public import Proven.UnifiedReduced.Proth120.Setup

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Internal evidence constructed from a successful ordinary, modular or CSR
    step. Public execution admissibility never assumes this record. -/
structure Certificate (profile : Standard.Profile) (cells : List Cell) (before after : RV.State)
    (image : TimedMemory.Image) (time : Nat) where
  first : RV.Reg
  second : Cell
  third : Cell
  inside : ∀ i : Fin 3, (![.register first,second,third] : Fin 3 → Cell) i ∈ cells
  value : BitVec 32
  target : BitVec 32
  assignment : Nat → ZMod profile.modulus
  zero : third = .register 0 → value = 0
  active : assignment 4 = 1
  columns : ∀ i ∈ CellView.columns,
    assignment i = (CellTokens.view image time first second third value).bank i
  start : (Row.start (⟨.machine,assignment⟩ : Row profile.modulus UnifiedFamily)) =
    PCState.boundary before.pc (Clock.encode time)
  finish : (Row.finish (⟨.machine,assignment⟩ : Row profile.modulus UnifiedFamily)) =
    PCState.boundary target (Clock.encode (time + 4))
  satisfies : FlatOperation.ConstraintsHoldFlat (Verification.environment assignment)
    (Modular.Construction.operations profile (ROM.wordsRV before) ++ UnifiedReduced.importedConstraintsTimestampLookups)
  entry : RVMachineProgramEntry
  family : entry.data.family = .unified
  built : rvMachineProgramEntryWith .unified before before.pc = some entry
  query : nativeDecoderQuery UnifiedReduced.importedConstraintsTraceColumns
    UnifiedReduced.importedConstraintsDecoderColumns assignment =
      (entry.data.row entry.pc).map (fun (n : Nat) => (n : ZMod profile.modulus))
  read : Bool
  readFlag : assignment 19 = if read then 1 else 0
  noRequest : assignment 18 = 0
  noSpecial5 : RV.decode (RV.read before.rom before.pc 4) ≠ some (.delegate .keccak)
  response : read = true → before.input.head? =
    some (Arithmetic.Word.mk (assignment 50).val (assignment 51).val).toBitVec
  agreement : RV.Same after { CellUpdate.update before third value with
    pc := target, input := before.input.drop read.toNat }

variable {profile : Standard.Profile} {cells : List Cell} {before after : RV.State}
  {image : TimedMemory.Image} {time : Nat}

def Certificate.row (cert : Certificate profile cells before after image time) : Row profile.modulus UnifiedFamily :=
  ⟨.machine,cert.assignment⟩

def Certificate.writes (cert : Certificate profile cells before after image time) : List TimedMemory.Write :=
  CellSchedule.writes image time ![.register cert.first,cert.second,cert.third] cert.value

def Certificate.nextImage (cert : Certificate profile cells before after image time) : TimedMemory.Image :=
  TimedMemory.finish image cert.writes

/-- Full imported source rows supply the common instruction interface. -/
theorem core_of_satisfies (profile : Standard.Profile) (before : RV.State) (w : Nat → ZMod profile.modulus)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment w)
      (Modular.Construction.operations profile (ROM.wordsRV before) ++ UnifiedReduced.importedConstraintsTimestampLookups)) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment w)
      (Standard.importedConstraints profile (Setup.tableWith (ROM.wordsRV before))) := by
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  cases profile
  · simpa only [Modular.Construction.operations, Standard.babyBear_operations] using core
  · exact Proth120.full_setup_holds core

theorem Certificate.core (cert : Certificate profile cells before after image time) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment cert.assignment)
      (Standard.importedConstraints profile (Setup.tableWith (ROM.wordsRV before))) :=
  core_of_satisfies profile before cert.assignment cert.satisfies

theorem boundary_word {p : Nat} [CircuitField p] (pc : BitVec 32) (clock : ZMod p × ZMod p) :
    (PCState.boundary pc clock).word.toBitVec = pc := by
  change (WordEncoding.word (p := p) pc.toNat).toBitVec = pc
  rw [WordEncoding.ofBitVec, Arithmetic.Word.ofBitVec_roundtrip]

theorem Certificate.pc (cert : Certificate profile cells before after image time) : after.pc = cert.target :=
  cert.agreement.1

theorem Certificate.rom (cert : Certificate profile cells before after image time) : after.rom = before.rom :=
  cert.agreement.2.2.1.trans (CellUpdate.rom before cert.third cert.value)

theorem Certificate.input (cert : Certificate profile cells before after image time) :
    after.input = before.input.drop cert.read.toNat := cert.agreement.2.2.2.2

theorem Certificate.finish_after (cert : Certificate profile cells before after image time) :
    cert.row.finish = PCState.boundary after.pc (Clock.encode (time + 4)) := by
  rw [cert.pc]
  exact cert.finish

theorem Certificate.consistent_next (cert : Certificate profile cells before after image time)
    (consistent : CellUpdate.Consistent cells before image) (aligned : ∀ cell ∈ cells, cell.Aligned) :
    CellUpdate.Consistent cells after cert.nextImage :=
  CellState.consistent_next cells before after image time ![.register cert.first,cert.second,cert.third]
    cert.value cert.target (before.input.drop cert.read.toNat) consistent cert.inside aligned cert.zero cert.agreement

theorem Certificate.before_next (cert : Certificate profile cells before after image time)
    (history : TimedMemory.Before image time) : TimedMemory.Before cert.nextImage (time + 4) :=
  CellSchedule.final_before image time _ cert.value history

theorem Certificate.memory_steps (cert : Certificate profile cells before after image time)
    (aligned : time % 4 = 0) : cert.row.memorySteps =
      Construction.edges (TimedMemory.nativeImage image) (cert.writes.map TimedMemory.Write.native) := by
  change (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
    (readToken cert.assignment port,writeToken UnifiedReduced.importedConstraintsTraceColumns cert.assignment port)) = _
  exact CellTokens.imported_edges cert.assignment image time cert.first cert.second cert.third cert.value aligned cert.columns

end Airbender.Trace.Construction.FieldRow
