module
public import Proven.Trace.Construction.RegisterCompleteness
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow.RotateWitness
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile r := if r = 6 then 4294967295 else if r = 9 then 0x12345678 else 0
  mem _ := 0
  rom address := if address = 65532 ∨ address = 65536 then 0xf3
    else if address = 65533 then 0x44
    else if address = 65534 ∨ address = 65542 then 0xc3
    else if address = 65535 then 0xc1
    else if address = 65537 ∨ address = 65538 then 0xc4
    else if address = 65539 then 0x8d else if address = 65540 then 0x73
    else if address = 65541 then 0x40 else if address = 65543 then 0x89 else 0

def first : RV.State := (before.setReg 9 0xa987edcb).nextInstr
def second : RV.State := (first.setReg 9 0).nextInstr
def after : RV.State := (second.setReg 0 4294967295).nextInstr

theorem execution : Execution Proth120.romEnd before [first, second, after] after := by
  exact .snoc (.snoc (.snoc (.nil) (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)

theorem supported : ∀ edge ∈ links before [first, second, after], DecodedInstruction edge.1 := by
  intro edge member
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨.xorRotate 0 9 6, by kernel_rfl⟩
  · exact ⟨.xorRotate 1 9 9, by kernel_rfl⟩
  · exact ⟨.xorRotate 2 0 6, by kernel_rfl⟩

/-- Native trace construction with rotations 16/12/8, full-width values, a PC
    carry, all-port aliasing and preprocessing of a discarded destination. -/
theorem native_trace : ∃ native : Proth120.WrapTrace,
    Proth120.NativeTraceInputs native before Trace.Witness.registerCells ∧
    native.rows.length = 3 ∧ native.terminal.word.toBitVec = after.pc ∧
    ∀ sink ∈ native.terminalMemory, ∃ cell ∈ Trace.Witness.registerCells,
      cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  exact complete execution supported (by decide)

end Airbender.Trace.Construction.RegisterRow.RotateWitness
