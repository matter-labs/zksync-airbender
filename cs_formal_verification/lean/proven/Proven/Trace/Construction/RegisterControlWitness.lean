module
public import Proven.Trace.Construction.RegisterCompleteness
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow.ControlWitness
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile r := if r = 6 then 65544 else if r = 7 then 65536 else 0
  mem _ := 0
  rom address := if address = 65532 then 0xef
    else if address = 65533 then 0x04
    else if address = 65534 then 0x80
    else if address = 65535 then 0x00
    else if address = 65540 then 0x67
    else if address = 65541 then 0x00
    else if address = 65542 then 0x13
    else if address = 65543 then 0x00
    else if address = 65544 then 0x63
    else if address = 65545 then 0x84
    else if address = 65546 then 0x74
    else if address = 65547 then 0x00
    else if address = 65552 then 0x63
    else if address = 65553 then 0x41
    else if address = 65554 then 0x93
    else if address = 65555 then 0x00
    else if address = 65556 then 0xe3
    else if address = 65557 then 0x74
    else if address = 65558 then 0x93
    else if address = 65559 then 0xfe else 0

def first : RV.State := (before.setPC 65540).setReg 9 65536
def second : RV.State := (first.setPC 65544).setReg 0 65544
def third : RV.State := second.setPC 65552
def fourth : RV.State := third.nextInstr
def after : RV.State := fourth.setPC 65532

theorem execution : Execution Proth120.romEnd before [first, second, third, fourth, after] after := by
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.nil) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl))
    (by kernel_rfl)) (by kernel_rfl)

theorem supported : ∀ edge ∈ links before [first, second, third, fourth, after], DecodedInstruction edge.1 := by
  intro edge member
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.control .jal 9 0 0 8, by kernel_rfl⟩
  · exact ⟨.control .jalr 0 6 0 1, by kernel_rfl⟩
  · exact ⟨.control .beq 0 9 7 8, by kernel_rfl⟩
  · exact ⟨.control .blt 0 6 9 2, by kernel_rfl⟩
  · exact ⟨.control .bgeu 0 6 9 (-24), by kernel_rfl⟩

/-- Jump and branch construction includes odd raw JALR targets, discarded link
    writes, an untaken two-byte offset, PC carry and a backward taken branch. -/
theorem native_trace : ∃ native : Proth120.WrapTrace,
    Proth120.NativeTraceInputs native before Trace.Witness.registerCells ∧
    native.rows.length = 5 ∧ native.terminal.word.toBitVec = after.pc ∧
    ∀ sink ∈ native.terminalMemory, ∃ cell ∈ Trace.Witness.registerCells,
      cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  exact complete execution supported (by decide)

end Airbender.Trace.Construction.RegisterRow.ControlWitness
