module
public import Proven.Trace.Construction.FieldPath
public import Proven.Trace.Construction.Stream
public import Human.Trace.Machine.ExternalInput

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem Certificate.isRead {profile cells before after image time}
    (cert : Certificate profile cells before after image time) : Machine.unifiedIsRead cert.row = cert.read := by
  change (cert.assignment 19 == 1) = cert.read
  rw [cert.readFlag]
  cases selected : cert.read <;> cases profile <;> decide +kernel

theorem Certificate.clock {profile cells before after image time}
    (cert : Certificate profile cells before after image time)
    (fits : time < 524288 * 524288) : cert.row.clock = time :=
  CellEvents.clock_value cert.assignment (CellTokens.view image time cert.first cert.second cert.third cert.value) fits cert.columns

theorem Path.clocks {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) (fits : finalTime < 524288 * 524288) :
    ∀ row ∈ rows, time ≤ row.clock := by
  revert fits
  induction path with
  | nil => intro _ row member; cases member
  | @cons before image time next rows after last finalTime cert stepped aligned tail ih =>
    intro fits row member
    have span := tail.length
    rcases List.mem_cons.mp member with same | member
    · subst row
      rw [cert.clock (by omega)]
    · have bound := ih fits row member
      omega

theorem Certificate.response_word {profile cells before after image time}
    (cert : Certificate profile cells before after image time) : Machine.unifiedResponse cert.row =
      (Arithmetic.Word.mk (cert.assignment 50).val (cert.assignment 51).val).toBitVec := by
  simp [Machine.unifiedResponse,Caller.destinationToken,writeToken,MemoryToken.word,
    MemoryPort.writeCode,WordColumns.code,UnifiedReduced.importedConstraintsMemoryPorts,
    UnifiedReduced.importedConstraintsTraceColumns,Certificate.row]

/-- Construct the independent stream-port relation in native clock order. -/
theorem Path.stream_path {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) (fits : finalTime < 524288 * 524288) :
    Stream.Path Row.clock Machine.unifiedIsRead Machine.unifiedResponse rows before.input := by
  revert fits
  induction path with
  | nil => intro _; exact .nil _
  | @cons before image time next rows after last finalTime cert stepped aligned tail ih =>
    intro fits
    refine .cons ?_ ?_ ?_
    · rw [cert.response_word,cert.isRead]
      exact cert.response
    · intro row member
      have bound := tail.clocks fits row member
      have span := tail.length
      rw [cert.clock (by omega)]
      omega
    · rw [cert.isRead,← cert.input]
      exact ih fits

theorem Path.stream {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) (fits : finalTime < 524288 * 524288) :
    ExternalStream.Ports Row.clock Machine.unifiedIsRead Machine.unifiedResponse rows before.input :=
  (path.stream_path fits).ports

/-- The terminal stream drops exactly the native selected-read count. -/
theorem Path.input_drop {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) :
    after.input = before.input.drop (ExternalStream.count Machine.unifiedIsRead rows) := by
  induction path with
  | nil => rfl
  | cons cert stepped aligned tail ih =>
    rw [ih,cert.input,List.drop_drop]
    cases selected : Machine.unifiedIsRead cert.row <;>
      simp [ExternalStream.count,selected,← cert.isRead,Nat.add_comm]

end Airbender.Trace.Construction.FieldRow
