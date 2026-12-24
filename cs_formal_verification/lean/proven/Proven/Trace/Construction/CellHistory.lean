module
public import Proven.Trace.Construction.CellUpdate

@[expose] public section
namespace Airbender.Trace.Construction.CellHistory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def event (time : Nat) (cell : Cell) (read write : BitVec 32) : MemoryAccess :=
  (time, cell.addressCode, Registers.code read, Registers.code write)

/-- The first two ports refresh their exact architectural reads; the last port
    updates its cell. Aliases impose no additional conditions. -/
theorem history (cells : List Cell) (before : RV.State) (ports : Fin 3 → Cell)
    (reads : Fin 3 → BitVec 32) (value : BitVec 32) (time : Nat)
    (inside : ∀ i, ports i ∈ cells) (actual : ∀ i, (ports i).readRV before = some (reads i)) :
    RVHistory cells
      [event (time + 2) (ports 2) (reads 2) value,
       event (time + 1) (ports 1) (reads 1) (reads 1),
       event time (ports 0) (reads 0) (reads 0)] before (CellUpdate.update before (ports 2) value) := by
  apply RVHistory.cons (cell := ports 2) (middle := before)
  · apply RVHistory.cons (cell := ports 1) (middle := before)
    · apply RVHistory.cons (cell := ports 0) (middle := before)
      · exact .nil before
      · exact inside 0
      · rfl
      · simpa only [event, Registers.decode_code] using actual 0
      · simpa only [event, Registers.decode_code] using CellUpdate.refresh before (ports 0) (reads 0) (actual 0)
    · exact inside 1
    · rfl
    · simpa only [event, Registers.decode_code] using actual 1
    · simpa only [event, Registers.decode_code] using CellUpdate.refresh before (ports 1) (reads 1) (actual 1)
  · exact inside 2
  · rfl
  · simpa only [event, Registers.decode_code] using actual 2
  · simpa only [event, Registers.decode_code] using CellUpdate.applies before (ports 2) value

end Airbender.Trace.Construction.CellHistory
