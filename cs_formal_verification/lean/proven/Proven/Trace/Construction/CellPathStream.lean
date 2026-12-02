module
public import Proven.Trace.Construction.CellPath
public import Proven.Trace.Construction.Stream

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem Certificate.clock {cells before image time} (cert : Certificate cells before image time)
    (fits : time < 524288 * 524288) : cert.row.clock = time := by
  exact CellEvents.clock_value cert.assignment (CellTokens.view image time cert.first cert.second cert.third cert.value) fits cert.columns

theorem Path.clocks {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) (fits : finalTime < 524288 * 524288) :
    ∀ row ∈ rows, time ≤ row.clock := by
  revert fits
  induction path with
  | nil => intro _ row member; cases member
  | @cons before image time next rows after last finalTime cert stepped pc rom input aligned tail ih =>
    intro fits row member
    have span := tail.length
    rcases List.mem_cons.mp member with same | member
    · subst row
      rw [cert.clock (by omega)]
    · have bound := ih fits row member
      omega

theorem Path.stream_path {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) (fits : finalTime < 524288 * 524288) :
    Stream.Path Row.clock Proth120.isRead (fun r => (Proth120.wordAt r.assignment 50).toBitVec) rows before.input := by
  revert fits
  induction path with
  | nil => intro _; exact .nil _
  | @cons before image time next rows after last finalTime cert stepped pc rom input aligned tail ih =>
    intro fits
    refine .cons cert.response ?_ ?_
    · intro row member
      have bound := tail.clocks fits row member
      have span := tail.length
      rw [cert.clock (by omega)]
      omega
    · rw [← input]
      exact ih fits

theorem Path.stream {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) (fits : finalTime < 524288 * 524288) :
    ExternalStream.Ports Row.clock Proth120.isRead (fun r => (Proth120.wordAt r.assignment 50).toBitVec) rows before.input :=
  (path.stream_path fits).ports

/-- The actual terminal stream drops exactly the selected native read count. -/
theorem Path.input_drop {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) :
    after.input = before.input.drop (ExternalStream.count Proth120.isRead rows) := by
  induction path with
  | nil => rfl
  | cons cert stepped pc rom input aligned tail ih =>
    rw [ih, input, List.drop_drop]
    cases selected : Proth120.isRead cert.row <;>
      simp [ExternalStream.count, selected, Nat.add_comm]

end Airbender.Trace.Construction.CellRow
