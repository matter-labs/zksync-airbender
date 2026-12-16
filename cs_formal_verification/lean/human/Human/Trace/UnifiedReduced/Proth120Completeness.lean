module
public import Human.Trace.UnifiedReduced.Proth120Inline
public import Human.Circuits.UnifiedReduced.Proth120Windows
public import Human.Helpers.UnifiedReduced.InstructionDomain

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120
open Trace
set_option autoImplicit false

/-- The shared CPU instruction domain, independent of either host profile. -/
abbrev InstructionAllowed := InstructionDomain.Allowed

/-- The finite architectural domain supplies tracked cells, supported fetched
    instructions, physical row capacity and the two real inline windows. RAM starts
    at zero and register seeds retain the public state. Input availability, alignment and
    writable addresses follow from successful execution. -/
structure ExecutionAdmissible (cells : List Cell) (initial : RV.State) (n : Nat) : Prop where
  distinct : cells.Nodup
  aligned : ∀ c ∈ cells, c.Aligned
  registers : ∀ r, Cell.register r ∈ cells
  capacity : 4 + 4 * n < Trace.timestampBase * Trace.timestampBase
  rows : n ≤ 2 ^ importedLayout.traceLog
  instructions : ∀ k < n, ∀ before, RV.runAt romEnd k initial = some before →
    ∃ i, RV.decode (RV.read before.rom before.pc 4) = some i ∧ InstructionAllowed cells before i
  zero_ram : ∀ address, Cell.ram address ∈ cells → RV.read initial.mem address 4 = 0
  windows : ∃ tops : Vector Nat 2, tops[0] < tops[1] ∧ tops[1] < 256 ∧
    cells = registerCells ++ InitsTeardowns.windowCells importedLayout tops.toList

/-- Every admissible successful architectural execution constructs all native
    gates, public queries, stream ports and state/RAM permutations, with exactly the
    physical row count and inline init/teardown tokens read from the actual rows. -/
def ExecutionCompletenessClaim : Prop :=
  ∀ cells initial n after, ExecutionAdmissible cells initial n → RV.runAt romEnd n initial = some after →
    ∃ native padded : WrapTrace, ∃ tops : Vector Nat 2,
      NativeTraceInputs native initial cells ∧ PaddedInputs padded initial cells ∧
      tops[0] < tops[1] ∧ tops[1] < 256 ∧
      cells = registerCells ++ InitsTeardowns.windowCells importedLayout tops.toList ∧ InlineBoundary padded tops ∧
      PaddingBoundary.active padded = native ∧ padded.rows.length = 2 ^ importedLayout.traceLog ∧ native.rows.length = n ∧
      native.terminal.word.toBitVec = after.pc ∧ after.input = initial.input.drop (ExternalStream.count isRead native.rows) ∧
      ∀ sink ∈ native.terminalMemory, ∃ cell ∈ cells,
        cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec

def ExecutionCompletenessSatisfiableClaim : Prop :=
  ∃ cells initial n after, ExecutionAdmissible cells initial n ∧ RV.runAt romEnd n initial = some after ∧
    n = 1 ∧ initial.input ≠ [] ∧ ∃ r,
      RV.decode (RV.read initial.rom initial.pc 4) = some (.inputRead r) ∧ after.input = initial.input.tail

end Airbender.UnifiedReduced.Proth120
