module
public import Proven.Trace.Construction.CellCompleteness
public import Proven.Trace.Construction.CellMemoryWitness
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Trace.Construction.CellRow.CSRWitness
open UnifiedReduced
set_option warningAsError true
set_option maxRecDepth 32768

def code (i : Nat) : BitVec 32 :=
  if i = 0 then 0x7c0014f3 else if i = 1 then 0x0093a023 else if i = 2 then 0x7c001573
    else if i = 3 then 0x00a484b3 else if i = 4 then 0x7c049073 else 0

def before : RV.State where
  pc := 65532
  regFile r := if r = 7 then 524288 else 0
  mem _ := 0
  input := [7,11,13]
  rom a := if 65532 ≤ a.toNat ∧ a.toNat < 65552 then
    BitVec.ofNat 8 ((code ((a.toNat - 65532) / 4)).toNat / 256 ^ ((a.toNat - 65532) % 4)) else 0

def first : RV.State := { (before.setReg 9 7).nextInstr with input := [11,13] }
def second : RV.State := (first.store 524288 7 4).nextInstr
def third : RV.State := { (second.setReg 10 11).nextInstr with input := [13] }
def fourth : RV.State := (third.setReg 9 18).nextInstr
def after : RV.State := fourth.nextInstr

theorem execution : Execution Proth120.romEnd before [first,second,third,fourth,after] after := by
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.nil) (by kernel_rfl)) (by kernel_rfl))
    (by kernel_rfl)) (by kernel_rfl)) (by kernel_rfl)

theorem supported : ∀ edge ∈ links before [first,second,third,fourth,after], Supported MemoryWitness.cells edge.1 := by
  intro edge member
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.csr true 9, by kernel_rfl, by change (9 : RV.Reg) ≠ 0; decide⟩
  · exact ⟨.memory true 0 7 9 0, by kernel_rfl, Or.inr (by decide)⟩
  · exact ⟨.csr true 10, by kernel_rfl, by change (10 : RV.Reg) ≠ 0; decide⟩
  · exact ⟨.register (.arithmetic .add 9 9 10 0), by kernel_rfl, trivial⟩
  · exact ⟨.csr false 9, by kernel_rfl, by change (9 : RV.Reg) ≠ 0; decide⟩

/-- Two supplied reads, a RAM write, arithmetic and a CSR write construct a
    complete native trace. The write consumes no input and the third input remains. -/
theorem native_trace : ∃ native : Proth120.WrapTrace,
    Proth120.NativeTraceInputs native before MemoryWitness.cells ∧ native.rows.length = 5 ∧
    native.terminal.word.toBitVec = after.pc ∧ ExternalStream.count Proth120.isRead native.rows = 2 ∧
    after.input = [13] ∧
    ∀ sink ∈ native.terminalMemory, ∃ cell ∈ MemoryWitness.cells,
      cell.addressCode = sink.address ∧ cell.readRV after = some sink.word.toBitVec := by
  obtain ⟨native, nativeInputs, length, pc, stream, memory⟩ := complete_with_stream MemoryWitness.cells
    MemoryWitness.distinct MemoryWitness.aligned MemoryWitness.registers execution supported (by decide)
  have consumed := congrArg List.length stream
  change 1 = List.length (List.drop (ExternalStream.count Proth120.isRead native.rows) [7,11,13]) at consumed
  rw [List.length_drop] at consumed
  refine ⟨native, nativeInputs, length, pc, ?_, rfl, memory⟩
  change 1 = 3 - ExternalStream.count Proth120.isRead native.rows at consumed
  omega

end Airbender.Trace.Construction.CellRow.CSRWitness
