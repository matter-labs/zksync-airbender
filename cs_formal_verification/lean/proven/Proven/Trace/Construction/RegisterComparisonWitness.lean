module
public import Proven.Trace.Construction.RegisterCompleteness
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow.ComparisonWitness
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile r := if r = 6 then 0x80000001 else if r = 7 then 31 else if r = 9 then 0x12345678 else 0
  mem _ := 0
  rom address := if address = 65532 then 0xb3
    else if address = 65533 then 0x24
    else if address = 65534 then 0x73
    else if address = 65535 then 0x00
    else if address = 65536 then 0xb3
    else if address = 65537 then 0x34
    else if address = 65538 then 0x73
    else if address = 65539 then 0x00
    else if address = 65540 then 0x93
    else if address = 65541 then 0xa4
    else if address = 65542 then 0xf4
    else if address = 65543 then 0xff
    else if address = 65544 then 0x13
    else if address = 65545 then 0x30
    else if address = 65546 then 0xf3
    else if address = 65547 then 0xff else 0

def first : RV.State := (before.setReg 9 1).nextInstr
def second : RV.State := (first.setReg 9 0).nextInstr
def third : RV.State := (second.setReg 9 0).nextInstr
def after : RV.State := (third.setReg 0 1).nextInstr

theorem execution : Execution Proth120.romEnd before [first, second, third, after] after := by
  exact .snoc (.snoc (.snoc (.snoc (.nil) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)

theorem supported : ∀ edge ∈ links before [first, second, third, after], DecodedInstruction edge.1 := by
  intro edge member
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨.comparison .slt 9 6 7 0, by kernel_rfl⟩
  · exact ⟨.comparison .sltu 9 6 7 0, by kernel_rfl⟩
  · exact ⟨.comparison .slti 9 9 0 (-1), by kernel_rfl⟩
  · exact ⟨.comparison .sltiu 0 6 0 (-1), by kernel_rfl⟩

/-- Signed and unsigned comparisons, including negative immediate, PC carry,
    register aliasing and a discarded write, construct a native trace. -/
theorem native_trace : ∃ native : Proth120.WrapTrace,
    Proth120.NativeTraceInputs native before Trace.Witness.registerCells ∧
    native.rows.length = 4 ∧ native.terminal.word.toBitVec = after.pc ∧
    ∀ sink ∈ native.terminalMemory, ∃ cell ∈ Trace.Witness.registerCells,
      cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  exact complete execution supported (by decide)

end Airbender.Trace.Construction.RegisterRow.ComparisonWitness
