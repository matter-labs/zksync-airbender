module
public import Proven.Trace.Construction.CellPathBuilder
public import Proven.Trace.Construction.CellTrace
public import Proven.Trace.Construction.CellInitial
public import Proven.Trace.Construction.RegisterInitial

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Architectural executions of the constructed register, memory and CSR forms
    construct complete native traces and terminal values on every tracked cell.
    The domain supplies address coverage, alignment and clock capacity only. -/
theorem complete_with_stream (cells : List Cell) (distinct : cells.Nodup)
    (cellsAligned : ∀ c ∈ cells, c.Aligned) (registers : ∀ r, Cell.register r ∈ cells) {before states after}
    (execution : Execution Proth120.romEnd before states after)
    (supported : ∀ edge ∈ links before states, Supported cells edge.1)
    (fits : 4 + 4 * states.length < 524288 * 524288) :
    ∃ native : Proth120.WrapTrace,
      Proth120.NativeTraceInputs native before cells ∧
      native.rows.length = states.length ∧ native.terminal.word.toBitVec = after.pc ∧
      after.input = before.input.drop (ExternalStream.count Proth120.isRead native.rows) ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ cells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  obtain ⟨rows, last, finalTime, path, length, final⟩ := build_path cells cellsAligned registers states before (CellInitial.initialImage before) 4
    execution.steps supported (CellInitial.consistent cells before cellsAligned) (CellInitial.before before) (by decide) fits
  rw [execution.endpoint] at path final
  let native := trace cells before after (CellInitial.initialImage before) last 4 finalTime rows
  refine ⟨native, path.native_inputs distinct cellsAligned (CellInitial.initial_image cells before cellsAligned) (by decide) (by decide) (by have span := path.length; omega)
    (CellInitial.initial_bounds before cells), length, boundary_word after.pc finalTime, path.input_drop, ?_⟩
  intro sink member
  obtain ⟨cell, present, rfl⟩ := List.mem_map.mp member
  refine ⟨cell, present, rfl, ?_⟩
  rw [RegisterRow.token_word]
  exact final cell present

/-- The terminal cell image of the complete native trace matches the actual
    architectural execution, with all native premises constructed internally. -/
theorem complete (cells : List Cell) (distinct : cells.Nodup)
    (cellsAligned : ∀ c ∈ cells, c.Aligned) (registers : ∀ r, Cell.register r ∈ cells) {before states after}
    (execution : Execution Proth120.romEnd before states after)
    (supported : ∀ edge ∈ links before states, Supported cells edge.1)
    (fits : 4 + 4 * states.length < 524288 * 524288) :
    ∃ native : Proth120.WrapTrace,
      Proth120.NativeTraceInputs native before cells ∧
      native.rows.length = states.length ∧ native.terminal.word.toBitVec = after.pc ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ cells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  obtain ⟨native, nativeInputs, length, pc, _, memory⟩ :=
    complete_with_stream cells distinct cellsAligned registers execution supported fits
  exact ⟨native, nativeInputs, length, pc, memory⟩

end Airbender.Trace.Construction.CellRow
