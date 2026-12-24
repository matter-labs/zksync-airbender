module
public import Proven.Trace.Construction.RegisterRow

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Public decoder membership depends on the ROM and PC, not on mutable state. -/
theorem decoded_congr (left right : RV.State) (rom : left.rom = right.rom) (pc : left.pc = right.pc)
    (query : Vector Proth120.F 9) : Proth120.Decoded left query ↔ Proth120.Decoded right query := by
  simp only [Proth120.Decoded, rom, pc]

def transportRows {setup otherSetup : Table Proth120.F (fields 10)}
    {decode otherDecode : Vector Proth120.F 9 → Prop}
    (rows : Proth120.PublicLookupRows setup decode) (setupEq : setup = otherSetup)
    (convert : ∀ v, decode v → otherDecode v) : Proth120.PublicLookupRows otherSetup otherDecode where
  generic := rows.generic
  pooled := by
    intro v member zero
    subst otherSetup
    exact rows.pooled v member zero
  decoder := fun v member => convert v (rows.decoder v member)

/-- Transport the locally constructed public rows to the execution's single ROM
    table and the row's imported starting PC. -/
theorem Certificate.public_evidence {before image time} (cert : Certificate before image time)
    (initial : RV.State) (rom : before.rom = initial.rom) :
    Proth120.NativeRowEvidence
      ({rows := [cert.row], rom := Proth120.tableWith (ROM.wordsRV initial),
        initial := cert.row.start, terminal := cert.row.finish, initialMemory := [], terminalMemory := []} :
        Proth120.WrapTrace) initial cert.row := by
  obtain ⟨oldRows, physical, arithmetic, matched⟩ := cert.native
  have pc : cert.row.start.word.toBitVec = before.pc := by
    rw [show cert.row.start = PCState.boundary before.pc (Clock.encode time) from cert.start]
    exact boundary_word before.pc time
  have same : ROM.wordsRV before = ROM.wordsRV initial := by
    funext index
    simp only [ROM.wordsRV, rom]
  let publicRows := transportRows oldRows (congrArg Proth120.tableWith same)
    (fun v h => (show Proth120.PublicDecode {initial with pc := cert.row.start.word.toBitVec}
      (Proth120.isRead cert.row) v from
      Or.inl ⟨cert.read, (decoded_congr before {initial with pc := cert.row.start.word.toBitVec}
        rom pc.symm v).mp h⟩))
  refine ⟨publicRows, physical, ?_, ?_⟩
  · change Proth120.NativeArithmetic physical cert.assignment
    exact arithmetic
  · simpa only [publicRows, transportRows] using matched

end Airbender.Trace.Construction.RegisterRow
