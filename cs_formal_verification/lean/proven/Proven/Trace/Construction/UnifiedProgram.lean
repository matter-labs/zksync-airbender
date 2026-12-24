module
public import Proven.Trace.Construction.FieldPathNative
public import Proven.Trace.Construction.UnifiedPublicSetup

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Successful fetches construct the actual native ROM domain of every row. -/
theorem Path.fetch_bounds {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) :
    ∀ row ∈ rows, row.start.word.toBitVec.toNat < 4194304 ∧ row.start.word.toBitVec.toNat % 4 = 0 := by
  induction path with
  | nil => intro row member; cases member
  | @cons before image time next rows after last finalTime cert stepped aligned tail ih =>
    intro row member
    rcases List.mem_cons.mp member with same | member
    · subst row
      have start : cert.row.start = PCState.boundary before.pc (Clock.encode time) := cert.start
      rw [start,boundary_word]
      unfold RV.stepAt at stepped
      split at stepped
      · rename_i guard
        have capacity : profile.romLimbs * 65536 ≤ 4194304 := by cases profile <;> decide
        exact ⟨by omega,guard.1⟩
      · cases stepped
    · exact ih row member

/-- The finite public image includes every actually fetched row, with loop-independent capacity. -/
theorem Path.addresses_cover {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) :
    ∀ row ∈ rows, row.start.word.toBitVec ∈
      ProgramImage.addresses (rows.map fun row => row.start.word.toBitVec) := by
  intro row member
  exact ProgramImage.address_mem _ _ (List.mem_map.mpr ⟨row,member,rfl⟩)
    (path.fetch_bounds row member).1 (path.fetch_bounds row member).2

/-- The genuine public ROM image inherits the special5 exclusion of its executed words. -/
theorem Path.program_noSpecial5 {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) (initial : RV.State)
    (rom : before.rom = initial.rom) :
    Machine.NoSpecial5 (ProgramImage.program initial (rows.map fun row => row.start.word.toBitVec)) := by
  intro entry member
  have fetched := Machine.Proofs.machine_entry_fetch (ProgramImage.image initial _) entry member
  rw [fetched.2.1]
  obtain ⟨pc,address,built⟩ := List.mem_filterMap.mp member
  rw [ProgramImage.entry_pc built]
  have present : pc ∈ rows.map (fun row => row.start.word.toBitVec) :=
    List.contains_iff_mem.mp (List.mem_filter.mp address).2
  obtain ⟨row,inside,same⟩ := List.mem_map.mp present
  rw [← same]
  exact path.noSpecial5 initial rom row inside

end Airbender.Trace.Construction.FieldRow
