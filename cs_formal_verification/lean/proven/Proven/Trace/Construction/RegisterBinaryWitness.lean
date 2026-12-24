module
public import Proven.Trace.Construction.RegisterCompleteness
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow.BinaryWitness
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile r := if r = 6 ∨ r = 7 then 4294967295 else if r = 9 then 0x12345678 else 0
  mem _ := 0
  rom address := if address = 65532 ∨ address = 65536 then 0xb3
    else if address = 65533 then 0x04 else if address = 65534 then 0x73
    else if address = 65537 then 0xc4 else if address = 65538 then 0x64
    else if address = 65540 then 0x33 else if address = 65541 then 0xe0
    else if address = 65542 then 0x74 else 0

def first : RV.State := (before.setReg 9 4294967294).nextInstr
def second : RV.State := (first.setReg 9 1).nextInstr
def after : RV.State := (second.setReg 0 4294967295).nextInstr

theorem execution : Execution Proth120.romEnd before [first, second, after] after := by
  exact .snoc (.snoc (.snoc (.nil) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)

theorem supported : ∀ edge ∈ links before [first, second, after], DecodedInstruction edge.1 := by
  intro edge member
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨.arithmetic .add 9 6 7 0, by kernel_rfl⟩
  · exact ⟨.binary .xor 9 9 6, by kernel_rfl⟩
  · exact ⟨.binary .or 0 9 7, by kernel_rfl⟩

/-- A mixed ADD/XOR/OR execution constructs native evidence, including aliased
    ports, a PC carry and preprocessing of the final discarded destination. -/
theorem native_trace : ∃ native : Proth120.WrapTrace,
    Proth120.NativeTraceInputs native before Trace.Witness.registerCells ∧
    native.rows.length = 3 ∧ native.terminal.word.toBitVec = after.pc ∧
    ∀ sink ∈ native.terminalMemory, ∃ cell ∈ Trace.Witness.registerCells,
      cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  exact complete execution supported (by decide)

end Airbender.Trace.Construction.RegisterRow.BinaryWitness
