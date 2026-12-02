module
public import Proven.Trace.Construction.CellCompleteness
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Trace.Construction.CellRow.MemoryWitness
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768

def cells : List Cell := Witness.registerCells ++ [.ram 0, .ram 524288]

theorem distinct : cells.Nodup := by decide +kernel

theorem aligned : ∀ c ∈ cells, c.Aligned := by
  intro c member
  rcases List.mem_append.mp member with reg | ram
  · exact Witness.registerCells_aligned c reg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ram
    rcases ram with rfl | rfl
    · change (0 : BitVec 32).toNat % 4 = 0
      decide
    · change (524288 : BitVec 32).toNat % 4 = 0
      decide

theorem registers : ∀ r, Cell.register r ∈ cells := by
  intro r
  exact List.mem_append_left _ (Witness.register_mem r)

def before : RV.State where
  pc := 65532
  regFile r := if r = 7 then 524288 else if r = 9 then 123 else 0
  mem a := if a = 0 then 0x01 else if a = 1 then 0xef else if a = 2 then 0xcd else if a = 3 then 0xab
    else if a = 524288 then 0xef else if a = 524289 then 0xbe else if a = 524290 then 0xad else if a = 524291 then 0xde else 0
  rom a := if a = 0 then 0x12
    else if a = 1 then 0x34
    else if a = 2 then 0x56
    else if a = 3 then 0x78
    else if a = 65532 then 0x83
    else if a = 65533 then 0x24
    else if a = 65534 then 0x03
    else if a = 65535 then 0x00
    else if a = 65536 then 0x23
    else if a = 65537 then 0xa0
    else if a = 65538 then 0x93
    else if a = 65539 then 0x00
    else if a = 65540 then 0x03
    else if a = 65541 then 0xa5
    else if a = 65542 then 0x03
    else if a = 65543 then 0x00
    else if a = 65544 then 0x03
    else if a = 65545 then 0x20
    else if a = 65546 then 0x13
    else if a = 65547 then 0x00 else 0

def first : RV.State := (before.setReg 9 0x78563412).nextInstr
def second : RV.State := (first.store 524288 0x78563412 4).nextInstr
def third : RV.State := (second.setReg 10 0x78563412).nextInstr
def after : RV.State := third.nextInstr

theorem execution : Execution Proth120.romEnd before [first,second,third,after] after := by
  exact .snoc (.snoc (.snoc (.snoc (.nil) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)

theorem supported : ∀ edge ∈ links before [first,second,third,after], Supported cells edge.1 := by
  intro edge member
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨.memory false 9 6 0 0, by kernel_rfl, Or.inr (by decide)⟩
  · exact ⟨.memory true 0 7 9 0, by kernel_rfl, Or.inr (by decide)⟩
  · exact ⟨.memory false 10 7 0 0, by kernel_rfl, Or.inr (by decide)⟩
  · exact ⟨.memory false 0 6 0 1, by kernel_rfl, Or.inl ⟨rfl,rfl⟩⟩

/-- ROM load with distinct shadow RAM, RAM store and subsequent load, PC carry,
    and a discarded unaligned load construct the complete native trace. -/
theorem native_trace : ∃ native : Proth120.WrapTrace,
    Proth120.NativeTraceInputs native before cells ∧ native.rows.length = 4 ∧
    native.terminal.word.toBitVec = after.pc ∧
    ∀ sink ∈ native.terminalMemory, ∃ cell ∈ cells,
      cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  exact complete cells distinct aligned registers execution supported (by decide)

end Airbender.Trace.Construction.CellRow.MemoryWitness
