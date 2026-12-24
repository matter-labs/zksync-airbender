module
public import Proven.Trace.Construction.RegisterPath

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def PublicEvidence (initial : RV.State) (row : Row proth120Modulus Proth120.Kind) : Prop :=
  ∃ (publicRows : Proth120.PublicLookupRows (Proth120.tableWith (ROM.wordsRV initial))
      (Proth120.PublicDecode {initial with pc := row.start.word.toBitVec} (Proth120.isRead row)))
      (physical : GKRAddress → Proth120.F),
    Proth120.NativeArithmetic physical row.assignment ∧ Proth120.NativeLookupsMatched publicRows.generic physical

/-- Every assembled row has its fetched instruction and native public lookup
    evidence in the single initial ROM, and makes no external stream request. -/
theorem Path.public_rows {before image time rows after last finalTime}
    (path : Path before image time rows after last finalTime) (initial : RV.State)
    (sameROM : before.rom = initial.rom) :
    ∀ row ∈ rows,
      row.start.word.toBitVec.toNat % 4 = 0 ∧ row.start.word.toBitVec.toNat + 4 ≤ Proth120.romEnd ∧
      row.assignment row.columns.execute = 1 ∧ PublicEvidence initial row ∧ Proth120.isRead row = false := by
  induction path with
  | nil => intro row member; cases member
  | @cons before image time next rows after last finalTime cert stepped pc rom aligned tail ih =>
    intro row member
    rcases List.mem_cons.mp member with equal | member
    · subst row
      have startPC : cert.row.start.word.toBitVec = before.pc := by
        rw [show cert.row.start = PCState.boundary before.pc (Clock.encode time) from cert.start, boundary_word]
      have fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ Proth120.romEnd := by
        unfold Proth120.step RV.stepAt at stepped
        split at stepped
        · assumption
        · cases stepped
      refine ⟨?_, ?_, cert.active, cert.public_evidence initial sameROM, cert.read⟩
      · simpa only [startPC] using fetch.1
      · simpa only [startPC] using fetch.2
    · exact ih (rom.trans sameROM) row member

end Airbender.Trace.Construction.RegisterRow
