module
public import Human.Helpers.Memory.RVHistory
public import Proven.Arithmetic.Word

@[expose] public section
namespace Airbender.Trace.Construction.Registers
open Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def code (value : BitVec 32) : Nat :=
  let word := Word.ofBitVec value
  Nat.pair word.lo word.hi

@[simp] theorem decode_code (value : BitVec 32) : memoryWord (code value) = value := by
  simpa only [memoryWord, code, Nat.unpair_pair] using Word.ofBitVec_roundtrip value

def event (time : Nat) (reg : RV.Reg) (read write : BitVec 32) : MemoryAccess :=
  (time, (Cell.register reg).addressCode, code read, code write)

def update (before : RV.State) (rd : RV.Reg) (value : BitVec 32) : RV.State :=
  if before.getReg rd = value then before else before.setReg rd value

theorem apply_read (before : RV.State) (reg : RV.Reg) :
    (Cell.register reg).applyRV (before.getReg reg) before = some before := by
  simp [Cell.applyRV, Cell.readRV]

theorem apply_write (before : RV.State) (rd : RV.Reg) (value : BitVec 32) :
    (Cell.register rd).applyRV value before = some (update before rd value) := by
  simp [Cell.applyRV, Cell.readRV, Cell.writeRV, update]
  split_ifs <;> rfl

/-- Refreshes read their architectural values and leave the state unchanged, even
    when ports alias. The final port performs the actual destination update. -/
theorem history (cells : List Cell) (before : RV.State) (rs1 rs2 rd : RV.Reg) (value : BitVec 32)
    (time : Nat) (first : Cell.register rs1 ∈ cells) (second : Cell.register rs2 ∈ cells)
    (destination : Cell.register rd ∈ cells) :
    RVHistory cells
      [event (time + 2) rd (before.getReg rd) value,
       event (time + 1) rs2 (before.getReg rs2) (before.getReg rs2),
       event time rs1 (before.getReg rs1) (before.getReg rs1)] before (update before rd value) := by
  apply RVHistory.cons (cell := .register rd) (middle := before)
  · apply RVHistory.cons (cell := .register rs2) (middle := before)
    · apply RVHistory.cons (cell := .register rs1) (middle := before)
      · exact .nil before
      · exact first
      · rfl
      · simp [event, Cell.readRV]
      · simpa only [event, decode_code] using apply_read before rs1
    · exact second
    · rfl
    · simp [event, Cell.readRV]
    · simpa only [event, decode_code] using apply_read before rs2
  · exact destination
  · rfl
  · simp [event, Cell.readRV]
  · simpa only [event, decode_code] using apply_write before rd value

theorem update_getReg (before : RV.State) (rd : RV.Reg) (value : BitVec 32)
    (zero : rd = 0 → value = 0) (reg : RV.Reg) :
    (update before rd value).getReg reg = if reg = rd then value else before.getReg reg := by
  by_cases retained : before.getReg rd = value
  all_goals by_cases atZero : rd = 0
  all_goals first
  | subst rd
    have equal := zero rfl
    subst value
    by_cases readZero : reg = 0 <;> simp_all [update, RV.State.getReg]
  | by_cases readZero : reg = 0 <;> by_cases same : reg = rd <;>
      simp_all [update, RV.State.getReg, RV.State.setReg]

theorem update_pc (before : RV.State) (rd : RV.Reg) (value : BitVec 32) :
    (update before rd value).pc = before.pc := by
  unfold update
  split <;> rfl

theorem update_rom (before : RV.State) (rd : RV.Reg) (value : BitVec 32) :
    (update before rd value).rom = before.rom := by
  unfold update
  split <;> rfl

theorem update_memory (before : RV.State) (rd : RV.Reg) (value : BitVec 32) :
    (update before rd value).mem = before.mem := by
  unfold update
  split <;> rfl

theorem update_input (before : RV.State) (rd : RV.Reg) (value : BitVec 32) :
    (update before rd value).input = before.input := by
  unfold update
  split <;> rfl

end Airbender.Trace.Construction.Registers
