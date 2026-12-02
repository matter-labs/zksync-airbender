module
public import Proven.Trace.Construction.UnifiedCyclePath
public import Proven.Trace.Construction.Stream
public import Human.Trace.Machine.ExternalInput

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedCycle
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem Path.clocks {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) (fits : finalTime < 524288 * 524288) :
    ∀ row ∈ rows, time ≤ row.clock := by
  revert fits
  induction path with
  | nil => intro _ row member; cases member
  | @cons before image time next rows workers after last finalTime cert stepped aligned tail ih =>
    intro fits row member
    have span := tail.length
    rcases List.mem_cons.mp member with same | member
    · subst row
      rw [cert.clock (by omega)]
    · have bound := ih fits row member
      omega

/-- Construct the independent stream-port relation in native clock order. -/
theorem Path.stream_path {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) (fits : finalTime < 524288 * 524288) :
    Stream.Path Row.clock Machine.unifiedIsRead Machine.unifiedResponse rows before.input := by
  revert fits
  induction path with
  | nil => intro _; exact .nil _
  | @cons before image time next rows workers after last finalTime cert stepped aligned tail ih =>
    intro fits
    refine .cons ?_ ?_ ?_
    · rw [cert.isRead]
      exact cert.response
    · intro row member
      have bound := tail.clocks fits row member
      have span := tail.length
      rw [cert.clock (by omega)]
      omega
    · rw [cert.isRead,← cert.input]
      exact ih fits

theorem Path.stream {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) (fits : finalTime < 524288 * 524288) :
    ExternalStream.Ports Row.clock Machine.unifiedIsRead Machine.unifiedResponse rows before.input :=
  (path.stream_path fits).ports

/-- The terminal stream drops exactly the native selected-read count. -/
theorem Path.input_drop {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) :
    after.input = before.input.drop (ExternalStream.count Machine.unifiedIsRead rows) := by
  induction path with
  | nil => rfl
  | cons cert stepped aligned tail ih =>
    rw [ih,cert.input,List.drop_drop]
    cases selected : Machine.unifiedIsRead cert.row <;>
      simp [ExternalStream.count,selected,← cert.isRead,Nat.add_comm]

end Airbender.Trace.Construction.UnifiedCycle
