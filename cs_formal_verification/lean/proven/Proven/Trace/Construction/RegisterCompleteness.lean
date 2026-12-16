module
public import Proven.Trace.Construction.RegisterPathBuilder
public import Proven.Trace.Construction.RegisterTrace
public import Proven.Trace.Construction.RegisterInitial

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Register-only architectural executions construct complete native Proth120
    traces, including public rows, clocks, state matching and memory matching.
    This theorem is a component of general execution completeness; its supported
    instruction predicate currently covers thirty-one ordinary forms, four XOR-rotate forms, and four modular forms. -/
theorem complete {before states after}
    (execution : Execution Proth120.romEnd before states after)
    (supported : ∀ edge ∈ links before states, DecodedInstruction edge.1)
    (fits : 4 + 4 * states.length < 524288 * 524288) :
    ∃ native : Proth120.WrapTrace,
      Proth120.NativeTraceInputs native before Witness.registerCells ∧
      native.rows.length = states.length ∧ native.terminal.word.toBitVec = after.pc ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ Witness.registerCells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  obtain ⟨rows, last, finalTime, path, length, final⟩ := build_path states before (initialImage before) 4
    execution.steps supported (initial_consistent before) (initial_before before) (by decide) fits
  rw [execution.endpoint] at path final
  let native := trace before after (initialImage before) last 4 finalTime rows
  refine ⟨native, path.native_inputs (initial_image before) (by decide) (by decide)
    (initial_bounds before), length, boundary_word after.pc finalTime, ?_⟩
  intro sink member
  obtain ⟨cell, present, rfl⟩ := List.mem_map.mp member
  refine ⟨cell, present, rfl, ?_⟩
  obtain ⟨reg, _, rfl⟩ := List.mem_map.mp present
  rw [token_word, final reg]
  rfl

end Airbender.Trace.Construction.RegisterRow
