module
public import Proven.Trace.Construction.CellCompleteness

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Expose the computed terminal image for populating physical inline teardown columns. -/
theorem complete_with_images (cells : List Cell) (distinct : cells.Nodup)
    (cellsAligned : ∀ c ∈ cells, c.Aligned) (registers : ∀ r, Cell.register r ∈ cells) {before states after}
    (execution : Execution Proth120.romEnd before states after)
    (supported : ∀ edge ∈ links before states, Supported cells edge.1)
    (fits : 4 + 4 * states.length < 524288 * 524288) :
    ∃ native : Proth120.WrapTrace, ∃ image : Image proth120Modulus,
      Proth120.NativeTraceInputs native before cells ∧
      native.rows.length = states.length ∧ native.terminal.word.toBitVec = after.pc ∧
      after.input = before.input.drop (ExternalStream.count Proth120.isRead native.rows) ∧
      native.initialMemory = cells.map (token (TimedMemory.nativeImage (CellInitial.initialImage before))) ∧
      native.terminalMemory = cells.map (token image) ∧
      ∀ cell ∈ cells, cell.readRV after = some (image cell).2 := by
  obtain ⟨rows, last, finalTime, path, length, final⟩ := build_path cells cellsAligned registers states before (CellInitial.initialImage before) 4
    execution.steps supported (CellInitial.consistent cells before cellsAligned) (CellInitial.before before) (by decide) fits
  rw [execution.endpoint] at path final
  let native := trace cells before after (CellInitial.initialImage before) last 4 finalTime rows
  exact ⟨native,TimedMemory.nativeImage last,path.native_inputs distinct cellsAligned (CellInitial.initial_image cells before cellsAligned)
    (by decide) (by decide) (by have span := path.length; omega) (CellInitial.initial_bounds before cells),
    length,boundary_word after.pc finalTime,path.input_drop,rfl,rfl,final⟩

end Airbender.Trace.Construction.CellRow
