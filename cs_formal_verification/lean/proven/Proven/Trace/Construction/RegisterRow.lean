module
public import Proven.Trace.Construction.RegisterContext
public import Proven.Trace.Construction.RegisterState
public import Proven.Trace.RVRowWitness
public import Proven.Final.Circuits.UnifiedReduced.Proth120Native
public import Human.Trace.UnifiedReduced.Proth120NativeTrace

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal evidence produced by an instruction constructor. This is proof
    machinery, not an admissibility premise for architectural executions. -/
structure Certificate (before : RV.State) (image : TimedMemory.Image) (time : Nat) where
  regs : Fin 3 → RV.Reg
  value : BitVec 32
  target : BitVec 32
  assignment : Nat → Proth120.F
  zero : regs 2 = 0 → value = 0
  active : assignment 4 = 1
  columns : ∀ i ∈ RegisterView.columns,
    assignment i = (RegisterTokens.view image time regs value).bank i
  start : (Row.start (⟨.machine, assignment⟩ : Row proth120Modulus Proth120.Kind)) =
    PCState.boundary before.pc (Clock.encode time)
  finish : (Row.finish (⟨.machine, assignment⟩ : Row proth120Modulus Proth120.Kind)) =
    PCState.boundary target (Clock.encode (time + 4))
  read : Proth120.isRead (⟨.machine, assignment⟩ : Row proth120Modulus Proth120.Kind) = false
  native : ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (ROM.wordsRV before))
      (Proth120.Decoded before)) (physical : GKRAddress → Proth120.F),
    Proth120.NativeArithmetic physical assignment ∧ Proth120.NativeLookupsMatched rows.generic physical

def Certificate.row {before image time} (cert : Certificate before image time) : Row proth120Modulus Proth120.Kind :=
  ⟨.machine, cert.assignment⟩

def Certificate.nextImage {before image time} (cert : Certificate before image time) : TimedMemory.Image :=
  TimedMemory.finish image (RegisterSchedule.writes image time cert.regs cert.value)

theorem boundary_word (pc : BitVec 32) (time : Nat) :
    (PCState.boundary (p := proth120Modulus) pc (Clock.encode time)).word.toBitVec = pc := by
  change (WordEncoding.word (p := proth120Modulus) pc.toNat).toBitVec = pc
  rw [WordEncoding.ofBitVec, Arithmetic.Word.ofBitVec_roundtrip]

/-- A constructed certificate identifies the actual next PC and preserves the
    register-image invariant of the actual successful RV step. -/
theorem Certificate.step {before image time} (cert : Certificate before image time)
    (after : RV.State) (stepped : Proth120.step before = some after)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ Proth120.romEnd) :
    after.pc = cert.target ∧ after.rom = before.rom ∧ after.input = before.input ∧
      (∀ r, (cert.nextImage (.register r)).2 = after.getReg r) := by
  obtain ⟨publicRows, physical, arithmetic, matched⟩ := cert.native
  have native := Proth120.native_row _ _ publicRows physical cert.assignment arithmetic matched
  have ctx := RegisterContext.context Witness.registerCells before image time 0 cert.regs cert.value
    cert.assignment consistent aligned fits cert.columns (fun i => Witness.register_mem _)
    Witness.registerCells_aligned fetch cert.active
  have core := Verification.holds_of_sublist native.1 (List.sublist_append_left _ _)
  have inputs : Proth120.RowInputs Witness.registerCells 0 cert.assignment before
      (Registers.update before (cert.regs 2) cert.value) := ⟨ctx, core, native.2 cert.active⟩
  have same := RegisterContext.agreement _ 0 cert.assignment before _ after inputs stepped
  have pc : after.pc = cert.target := by
    have finishWord := congrArg (fun s => s.word.toBitVec) cert.finish
    rw [boundary_word] at finishWord
    exact same.1.trans finishWord
  refine ⟨pc, ?_, ?_, ?_⟩
  · exact same.2.2.1.trans (Registers.update_rom before _ _)
  · exact same.2.2.2.2.trans (Registers.update_input before _ _)
  · exact RegisterState.consistent_next before after image time cert.regs cert.value _ consistent cert.zero same

end Airbender.Trace.Construction.RegisterRow
