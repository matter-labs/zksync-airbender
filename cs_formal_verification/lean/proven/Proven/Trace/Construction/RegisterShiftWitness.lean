module
public import Proven.Trace.Construction.RegisterCompleteness
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow.ShiftWitness
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile r := if r = 6 then 0x80000001 else if r = 7 then 31 else if r = 9 then 0x12345678 else 0
  mem _ := 0
  rom address := if address = 65532 then 0xb3 else if address = 65533 then 0x54
    else if address = 65534 then 0x73 else if address = 65535 then 0x40
    else if address = 65536 ∨ address = 65540 then 0x93
    else if address = 65537 ∨ address = 65541 then 0xd4
    else if address = 65538 then 0xf4 else if address = 65539 then 0x01
    else if address = 65542 then 0x84 else if address = 65543 then 0x69
    else if address = 65544 then 0x13 else if address = 65545 then 0x10
    else if address = 65546 then 0x03 else 0

def first : RV.State := (before.setReg 9 4294967295).nextInstr
def second : RV.State := (first.setReg 9 1).nextInstr
def third : RV.State := (second.setReg 9 0x01000000).nextInstr
def after : RV.State := (third.setReg 0 0x80000001).nextInstr

theorem execution : Execution Proth120.romEnd before [first, second, third, after] after := by
  exact .snoc (.snoc (.snoc (.snoc (.nil) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)

theorem supported : ∀ edge ∈ links before [first, second, third, after], DecodedInstruction edge.1 := by
  intro edge member
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨.shift .sra 9 6 7 0, by kernel_rfl⟩
  · exact ⟨.shift .srli 9 9 0 31, by kernel_rfl⟩
  · exact ⟨.shift .rev8 9 9 0 0, by kernel_rfl⟩
  · exact ⟨.shift .slli 0 6 0 0, by kernel_rfl⟩

/-- Native trace construction for signed and immediate shifts and byte reversal,
    including amounts31/0, PC carry, aliased registers and a discarded write. -/
theorem native_trace : ∃ native : Proth120.WrapTrace,
    Proth120.NativeTraceInputs native before Trace.Witness.registerCells ∧
    native.rows.length = 4 ∧ native.terminal.word.toBitVec = after.pc ∧
    ∀ sink ∈ native.terminalMemory, ∃ cell ∈ Trace.Witness.registerCells,
      cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  exact complete execution supported (by decide)

end Airbender.Trace.Construction.RegisterRow.ShiftWitness
