module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.CellReads
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Update

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def Mode.size (mode : Mode) : Nat := if mode.byte then 1 else 2

theorem Mode.shape (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    mode.instruction rd rs1 rs2 offset =
      if mode.store then .store mode.size rs2 rs1 offset else .load mode.size mode.signed rd rs1 offset := by
  cases mode <;> rfl

theorem offset_guards (mode : Mode) (args : Arguments) (conditions : Conditions mode args) :
    byteOffset args+mode.size ≤ 4 ∧ byteOffset args%mode.size = 0 := by
  simp only [byte_offset]
  cases byte : mode.byte
  · have aligned := conditions.halfAligned byte
    simp only [Mode.size,byte,Bool.false_eq_true,ite_false]
    change address args%2 = 0 at aligned
    omega
  · simp only [Mode.size,byte,ite_true,Nat.mod_one]
    exact ⟨by omega,trivial⟩

theorem cell_writable (mode : Mode) (args : Arguments) (conditions : Conditions mode args)
    (store : mode.store = true) : 4194304 ≤ cell args := by
  have region := conditions.storeRam store
  unfold romBit at region
  split at region
  · contradiction
  · omega

theorem execute (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) (nonzero : mode.store = false → rd ≠ 0)
    (conditions : Conditions mode (stateArguments mode before rd rs1 rs2 offset))
    (pcFits : before.pc.toNat+4 < 4294967296) :
    RV.exec before (mode.instruction rd rs1 rs2 offset) =
      some (Construction.CellUpdate.write before (ports mode before rd rs1 rs2 offset 2)
        (result mode (ROM.wordsRV before) (stateArguments mode before rd rs1 rs2 offset))).nextInstr := by
  let args := stateArguments mode before rd rs1 rs2 offset
  have guards := offset_guards mode args conditions
  have size : mode.size = 1 ∨ mode.size = 2 := by unfold Mode.size; split <;> simp
  have addr := state_address_word mode before rd rs1 rs2 offset
  have aligned := cell_word_aligned before rs1 offset
  rw [Mode.shape]
  cases store : mode.store
  · simp only [Bool.false_eq_true,ite_false]
    have step := RV.exec_load_subword before mode.size size mode.signed rd rs1 offset
      (cellWord before rs1 offset) (byteOffset args) (nonzero store) addr aligned guards.1 guards.2
    have value := load_result mode (ROM.wordsRV before) args conditions store
    rw [state_read_word mode before rd rs1 rs2 offset store] at value
    change result mode (ROM.wordsRV before) args = RV.extendLoad mode.signed
      ((RV.read before.loadView (cellWord before rs1 offset) 4 >>> (8*byteOffset args)).setWidth (8*mode.size)) at value
    rw [← value] at step
    simpa [ports,store,Construction.CellUpdate.write] using step
  · simp only [ite_true]
    have bytes := store_encoding mode (ROM.wordsRV before) (parameters mode before time history rd rs1 rs2 offset)
      args conditions pcFits store
    rw [state_second_store mode before rd rs1 rs2 offset store,state_old_store mode before rd rs1 rs2 offset store] at bytes
    have writable := cell_writable mode args conditions store
    change 4194304 ≤ cell (stateArguments mode before rd rs1 rs2 offset) at writable
    rw [state_cell,← cell_word_nat before rs1 offset] at writable
    have step := RV.exec_store_subword before mode.size size rs2 rs1 offset
      (cellWord before rs1 offset) (result mode (ROM.wordsRV before) args) (byteOffset args)
      addr aligned writable guards.1 guards.2 bytes
    simpa [ports,store,Construction.CellUpdate.write] using step

theorem agreement (mode : Mode) (before after : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) (nonzero : mode.store = false → rd ≠ 0)
    (premises : Inputs (mode.instruction rd rs1 rs2 offset) before after time history) :
    after.pc = before.pc+4 ∧
      RV.Same after {Construction.CellUpdate.update before (ports mode before rd rs1 rs2 offset 2)
        (result mode (ROM.wordsRV before) (stateArguments mode before rd rs1 rs2 offset)) with pc := after.pc, input := before.input} := by
  have executed := execute mode before time history rd rs1 rs2 offset nonzero
    (state_conditions mode before after rd rs1 rs2 offset nonzero premises.fetched premises.stepped) (AddSub.pc_fits premises)
  have actual := Construction.FieldAgreement.execution .babyBear before after _ premises.fetched premises.stepped
  have actualExec : RV.execAt RV.ROM_END before (mode.instruction rd rs1 rs2 offset) = some after := actual.2.2
  rw [RV.execAt_default] at actualExec
  obtain rfl := Option.some.inj (actualExec.symm.trans executed)
  have writePC : (Construction.CellUpdate.write before (ports mode before rd rs1 rs2 offset 2)
      (result mode (ROM.wordsRV before) (stateArguments mode before rd rs1 rs2 offset))).pc = before.pc := by
    cases ports mode before rd rs1 rs2 offset 2 <;> rfl
  refine ⟨congrArg (fun pc : BitVec 32 => pc+4) writePC,?_⟩
  have same := (update_same_write before (ports mode before rd rs1 rs2 offset 2)
    (result mode (ROM.wordsRV before) (stateArguments mode before rd rs1 rs2 offset))).nextInstr
  simpa only [RV.State.nextInstr,writePC,Construction.CellUpdate.pc,Construction.CellUpdate.input] using same

end Airbender.Compiler.CPUCompleteness.SubwordMemory
