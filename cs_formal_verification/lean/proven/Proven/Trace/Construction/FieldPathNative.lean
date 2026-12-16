module
public import Proven.Trace.Construction.FieldPath
public import Proven.Trace.Construction.FieldRowNative

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Construct every actual native row certificate against one public ROM image. -/
theorem Path.native_rows {cells before image time rows after last finalTime}
    (path : Path .babyBear cells before image time rows after last finalTime)
    (initial : RV.State) (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (rom : before.rom = initial.rom)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program)
    (covered : ∀ row ∈ rows, row.start.word.toBitVec ∈ addresses) :
    ∃ certified : List (Compiler.UnifiedLogicalRowCertificate (Compiler.NativePublicSetup.rows initial program)),
      certified.map (fun cert => cert.row) = rows := by
  revert rom covered
  induction path with
  | nil => intro _ _; exact ⟨[],rfl⟩
  | @cons before image time next rows after last finalTime cert stepped aligned tail ih =>
    intro rom covered
    have address : before.pc ∈ addresses := by
      have present := covered cert.row List.mem_cons_self
      have start : cert.row.start = PCState.boundary before.pc (Clock.encode time) := cert.start
      rw [start,boundary_word] at present
      exact present
    obtain ⟨certified,same⟩ := ih (cert.rom.trans rom)
      (fun row member => covered row (List.mem_cons_of_mem _ member))
    refine ⟨cert.native initial addresses program rom publicImage address :: certified,?_⟩
    rw [List.map_cons,cert.native_row,same]

/-- Every fetched CPU word retains the required special5 exclusion in the initial ROM. -/
theorem Path.noSpecial5 {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) (initial : RV.State)
    (rom : before.rom = initial.rom) :
    ∀ row ∈ rows, RV.decode (RV.read initial.rom row.start.word.toBitVec 4) ≠ some (.delegate .keccak) := by
  revert rom
  induction path with
  | nil => intro _ row member; cases member
  | @cons before image time next rows after last finalTime cert stepped aligned tail ih =>
    intro rom row member
    rcases List.mem_cons.mp member with same | member
    · subst row
      have start : cert.row.start = PCState.boundary before.pc (Clock.encode time) := cert.start
      rw [start,boundary_word,← rom]
      exact cert.noSpecial5
    · exact ih (cert.rom.trans rom) row member

/-- These CPU-only paths construct no delegation requests. -/
theorem Path.noRequest {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) :
    ∀ row ∈ rows, row.assignment 18 = 0 := by
  induction path with
  | nil => intro row member; cases member
  | cons cert stepped aligned tail ih =>
    intro row member
    rcases List.mem_cons.mp member with same | member
    · subst row; exact cert.noRequest
    · exact ih row member

end Airbender.Trace.Construction.FieldRow
