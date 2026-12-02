module
public import Proven.Trace.Construction.CellPublic
public import Proven.Final.Circuits.UnifiedReduced.Proth120Input
public import Proven.Trace.Construction.CellContext
public import Proven.Trace.Construction.CellState
public import Proven.Trace.RVRowWitness
public import Proven.Final.Circuits.UnifiedReduced.Proth120Native
public import Human.Trace.UnifiedReduced.Proth120NativeTrace

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal evidence produced by an instruction constructor. This is proof
    machinery, not an admissibility premise for architectural executions. -/
structure Certificate (cells : List Cell) (before : RV.State) (image : TimedMemory.Image) (time : Nat) where
  first : RV.Reg
  second : Cell
  third : Cell
  inside : ∀ i : Fin 3, (![.register first,second,third] : Fin 3 → Cell) i ∈ cells
  value : BitVec 32
  target : BitVec 32
  assignment : Nat → Proth120.F
  zero : third = .register 0 → value = 0
  active : assignment 4 = 1
  columns : ∀ i ∈ CellView.columns,
    assignment i = (CellTokens.view image time first second third value).bank i
  start : (Row.start (⟨.machine, assignment⟩ : Row proth120Modulus Proth120.Kind)) =
    PCState.boundary before.pc (Clock.encode time)
  finish : (Row.finish (⟨.machine, assignment⟩ : Row proth120Modulus Proth120.Kind)) =
    PCState.boundary target (Clock.encode (time + 4))
  response : Proth120.CSRResponse assignment before
    (Proth120.isRead (⟨.machine, assignment⟩ : Row proth120Modulus Proth120.Kind))
  native : ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (ROM.wordsRV before))
      (Proth120.PublicDecode before (Proth120.isRead (⟨.machine, assignment⟩ : Row proth120Modulus Proth120.Kind)))) (physical : GKRAddress → Proth120.F),
    Proth120.NativeArithmetic physical assignment ∧ Proth120.NativeLookupsMatched rows.generic physical

def Certificate.row {cells before image time} (cert : Certificate cells before image time) : Row proth120Modulus Proth120.Kind :=
  ⟨.machine, cert.assignment⟩

def Certificate.nextImage {cells before image time} (cert : Certificate cells before image time) : TimedMemory.Image :=
  TimedMemory.finish image (CellSchedule.writes image time ![.register cert.first,cert.second,cert.third] cert.value)

theorem boundary_word (pc : BitVec 32) (time : Nat) :
    (PCState.boundary (p := proth120Modulus) pc (Clock.encode time)).word.toBitVec = pc := by
  change (WordEncoding.word (p := proth120Modulus) pc.toNat).toBitVec = pc
  rw [WordEncoding.ofBitVec, Arithmetic.Word.ofBitVec_roundtrip]

/-- A constructed certificate identifies the actual next PC and preserves the
    cell-image invariant of the actual successful RV step. -/
theorem Certificate.step {cells before image time} (cert : Certificate cells before image time)
    (after : RV.State) (stepped : Proth120.step before = some after)
    (consistent : CellUpdate.Consistent cells before image)
    (cellsAligned : ∀ c ∈ cells, c.Aligned)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ Proth120.romEnd) :
    after.pc = cert.target ∧ after.rom = before.rom ∧ after.input = before.input.drop (Proth120.isRead cert.row).toNat ∧
      CellUpdate.Consistent cells after cert.nextImage := by
  obtain ⟨publicRows, physical, arithmetic, matched⟩ := cert.native
  have native := Proth120.native_row _ _ publicRows physical cert.assignment arithmetic matched
  have ctx := CellContext.context cells before image time 0 cert.first cert.second cert.third cert.value
    cert.assignment consistent aligned fits cert.columns cert.inside
    cellsAligned fetch cert.active
  have core := Verification.holds_of_sublist native.1 (List.sublist_append_left _ _)
  let guessed := CellUpdate.update before cert.third cert.value
  let finalPC := (Arithmetic.Word.mk (cert.assignment 30).val (cert.assignment 31).val).toBitVec
  have same : RV.Same after {guessed with pc := finalPC, input := before.input.drop (Proth120.isRead cert.row).toNat} := by
    rcases native.2 cert.active with ⟨notRead, decoded⟩ | decoded
    · change Proth120.isRead cert.row = false at notRead
      have inputs : Proth120.RowInputs cells 0 cert.assignment before guessed := ⟨ctx, core, decoded⟩
      have result := CellContext.agreement cells 0 cert.assignment before guessed after inputs stepped
      rw [notRead, Bool.toNat_false, List.drop_zero, ← CellUpdate.input before cert.third cert.value]
      exact result
    · have inputs : Proth120.CSRInputs cells 0 cert.assignment before guessed (Proth120.isRead cert.row) :=
        ⟨ctx, core, decoded, cert.response⟩
      obtain ⟨next, step, result⟩ := Proth120.csr_row_soundness cells 0 cert.assignment before guessed _ inputs
      rw [stepped] at step
      obtain rfl := Option.some.inj step
      exact result
  have pc : after.pc = cert.target := by
    have finishWord := congrArg (fun s => s.word.toBitVec) cert.finish
    rw [boundary_word] at finishWord
    exact same.1.trans finishWord
  refine ⟨pc, ?_, ?_, ?_⟩
  · exact same.2.2.1.trans (CellUpdate.rom before _ _)
  · exact same.2.2.2.2
  · exact CellState.consistent_next cells before after image time ![.register cert.first,cert.second,cert.third]
      cert.value ((Arithmetic.Word.mk (cert.assignment 30).val (cert.assignment 31).val).toBitVec)
      (before.input.drop (Proth120.isRead cert.row).toNat) consistent cert.inside cellsAligned cert.zero same

end Airbender.Trace.Construction.CellRow
