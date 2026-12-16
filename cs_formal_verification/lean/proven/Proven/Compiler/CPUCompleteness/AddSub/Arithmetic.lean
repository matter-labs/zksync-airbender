module
public import Proven.Compiler.CPUCompleteness.AddSub.Semantics
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.FieldRow

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open Trace NativeArithmetic UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def arithmeticMode : Reference.RiscV.Opcode → Standard.Construction.Arithmetic.Mode
  | .add => .add | .addi => .addImmediate | .sub => .sub | .lui => .lui | .auipc => .auipc

theorem instruction_eq (op : Reference.RiscV.Opcode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) :
    (arithmeticMode op).instruction rd rs1 rs2 immediate = arithmeticInstruction op rd rs1 rs2 immediate := by
  cases op <;> rfl

theorem arithmetic_fields (op : Reference.RiscV.Opcode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) :
    ∃ data, rvMachineDecoderFields .unrolledFullUnsigned (arithmeticInstruction op rd rs1 rs2 immediate) = some data ∧
      data.family = .pooled .addSub := by
  cases op <;> by_cases zero : rd = 0#5
  all_goals simp [arithmeticInstruction,rvMachineDecoderFields,rvMachineExtraFields,Trace.rvPooledDecoderFields,
    Trace.rvDecoderFields,Trace.arithmeticFields,Trace.pooledArithmeticFamily,
    DecoderData.mapFamily,RVMachineDecoderData.ofOrdinary,zero,Option.orElse]

theorem pc_fits {instruction : RV.Instr} {before after : RV.State} {time : Nat} {history : Cell → Nat}
    (premises : Inputs instruction before after time history) : before.pc.toNat+4 < 4294967296 := by
  have step := premises.stepped
  unfold RV.stepAt at step
  split at step
  · have bound : RV.ROM_END < 4294967296 := by decide
    omega
  · cases step

theorem arithmetic_complete : AddSubArithmeticCompletenessClaim := by
  intro op rd rs1 rs2 immediate before after time history premises
  let mode := arithmeticMode op
  have fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 immediate) := by
    rw [instruction_eq]; exact premises.fetched
  let cert := Standard.Construction.Arithmetic.buildFieldRow .babyBear registers before after (initialImage before history) time
    mode rd rs1 rs2 immediate (register_consistent before history) register_mem registers_aligned
    premises.history (pc_fits premises) premises.clock premises.capacity fetched premises.stepped
  apply complete_of_frame _ before after time history premises cert ?_ (arithmetic_fields op rd rs1 rs2 immediate)
  have reading : (arithmeticInstruction op rd rs1 rs2 immediate).readsInput = false := by cases op <;> rfl
  rw [reading]
  change cert.read = false
  dsimp only [cert]
  unfold Standard.Construction.Arithmetic.buildFieldRow
  split
  · rename_i zero
    subst rd
    rfl
  · rfl

end Airbender.Compiler.CPUCompleteness.AddSub
