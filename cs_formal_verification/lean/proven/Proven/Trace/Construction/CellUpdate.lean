module
public import Proven.Trace.RVHistoryFrame
public import Proven.Trace.Construction.Registers
public import Proven.Trace.Construction.TimedMemory

@[expose] public section
namespace Airbender.Trace.Construction.CellUpdate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def write (before : RV.State) (cell : Cell) (value : BitVec 32) : RV.State :=
  match cell with
  | .register reg => before.setReg reg value
  | .ram address => before.store address value 4

def update (before : RV.State) (cell : Cell) (value : BitVec 32) : RV.State :=
  if cell.readRV before = some value then before else write before cell value

theorem write_applies (before : RV.State) (cell : Cell) (value : BitVec 32) :
    cell.writeRV value before = some (write before cell value) := by cases cell <;> rfl

theorem applies (before : RV.State) (cell : Cell) (value : BitVec 32) :
    cell.applyRV value before = some (update before cell value) := by
  unfold Cell.applyRV update
  split
  · rfl
  · exact write_applies before cell value

theorem refresh (before : RV.State) (cell : Cell) (value : BitVec 32)
    (read : cell.readRV before = some value) : cell.applyRV value before = some before := by
  simp [Cell.applyRV, read]

theorem readback (before : RV.State) (cell : Cell) (value : BitVec 32)
    (zero : cell = .register 0 → value = 0) (aligned : cell.Aligned) :
    cell.readRV (update before cell value) = some value := by
  unfold update
  split
  · assumption
  · obtain ⟨after, applied, actualRead⟩ := Proofs.writeRV_readback cell value before zero aligned
    obtain rfl := Option.some.inj ((write_applies before cell value).symm.trans applied)
    exact actualRead

theorem frame (before : RV.State) (cell other : Cell) (value old : BitVec 32)
    (different : other ≠ cell) (aligned : cell.Aligned) (otherAligned : other.Aligned)
    (read : other.readRV before = some old) : other.readRV (update before cell value) = some old :=
  Proofs.applyRV_frame (applies before cell value) different aligned otherAligned read

theorem pc (before : RV.State) (cell : Cell) (value : BitVec 32) : (update before cell value).pc = before.pc := by
  unfold update
  split
  · rfl
  · cases cell <;> rfl

theorem rom (before : RV.State) (cell : Cell) (value : BitVec 32) : (update before cell value).rom = before.rom := by
  unfold update
  split
  · rfl
  · cases cell <;> rfl

theorem input (before : RV.State) (cell : Cell) (value : BitVec 32) : (update before cell value).input = before.input := by
  unfold update
  split
  · rfl
  · cases cell <;> rfl

theorem read_pc (before : RV.State) (cell : Cell) (pc : BitVec 32) :
    cell.readRV {before with pc := pc} = cell.readRV before := by cases cell <;> rfl

theorem read_controls (before : RV.State) (cell : Cell) (pc : BitVec 32) (stream : List (BitVec 32)) :
    cell.readRV {before with pc := pc, input := stream} = cell.readRV before := by cases cell <;> rfl

def Consistent (cells : List Cell) (before : RV.State) (image : TimedMemory.Image) : Prop :=
  ∀ cell ∈ cells, cell.readRV before = some (image cell).2

theorem consistent_update (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (cell : Cell) (value : BitVec 32) (consistent : Consistent cells before image)
    (inside : cell ∈ cells) (aligned : ∀ c ∈ cells, c.Aligned)
    (zero : cell = .register 0 → value = 0) :
    ∀ c ∈ cells, c.readRV (update before cell value) = some (if c = cell then value else (image c).2) := by
  intro c member
  by_cases same : c = cell
  · subst c
    simpa using readback before cell value zero (aligned cell inside)
  · rw [ite_eq_right same]
    exact frame before cell c value _ same (aligned cell inside) (aligned c member) (consistent c member)

end Airbender.Trace.Construction.CellUpdate
