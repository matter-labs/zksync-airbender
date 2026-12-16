module
public import Proven.Trace.Construction.CellRow

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Transport the locally constructed public rows to the execution's single ROM
    table and the row's imported starting PC. -/
theorem Certificate.public_evidence {cells before image time} (cert : Certificate cells before image time)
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
    (fun v h => (public_decoded_congr before {initial with pc := cert.row.start.word.toBitVec}
      rom pc.symm (Proth120.isRead cert.row) v).mp h)

  refine ⟨publicRows, physical, ?_, ?_⟩
  · change Proth120.NativeArithmetic physical cert.assignment
    exact arithmetic
  · simpa only [publicRows, transportRows] using matched

end Airbender.Trace.Construction.CellRow
