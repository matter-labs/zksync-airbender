module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Conditions
public import Proven.Compiler.CPUCompleteness.SubwordMemory.ResultSemantics

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem cell_readable (before : RV.State) (rs1 : RV.Reg) (offset : BitVec 32) :
    (cellWord before rs1 offset).toNat+4 ≤ 4294967296 := by
  rw [cell_word_nat]
  have bound := cell_bound (baseArguments before rs1 offset)
  have aligned := (cell_parts (baseArguments before rs1 offset)).2.2.2
  omega

theorem cell_read (before : RV.State) (rs1 : RV.Reg) (offset : BitVec 32) :
    (Cell.ram (cellWord before rs1 offset)).readRV before = some (RV.read before.mem (cellWord before rs1 offset) 4) := by
  exact ite_eq_left (cell_readable before rs1 offset)

theorem state_second_load (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (load : mode.store = false) :
    (stateArguments mode before rd rs1 rs2 offset).second = RV.read before.mem (cellWord before rs1 offset) 4 := by
  simp only [stateArguments,ports,Matrix.cons_val_one,load,Bool.false_eq_true,ite_false]
  change ((Cell.ram (cellWord before rs1 offset)).readRV before).getD 0 = _
  rw [cell_read]
  rfl

theorem state_second_store (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (store : mode.store = true) : (stateArguments mode before rd rs1 rs2 offset).second = before.getReg rs2 := by
  simp [stateArguments,ports,store,Cell.readRV]

theorem state_old_store (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (store : mode.store = true) :
    (stateArguments mode before rd rs1 rs2 offset).old = RV.read before.mem (cellWord before rs1 offset) 4 := by
  simp only [stateArguments,ports,Matrix.cons_val_two,store,ite_true]
  change ((Cell.ram (cellWord before rs1 offset)).readRV before).getD 0 = _
  rw [cell_read]
  rfl

theorem state_read_word (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (load : mode.store = false) :
    readWord (ROM.wordsRV before) (stateArguments mode before rd rs1 rs2 offset) =
      RV.read before.loadView (cellWord before rs1 offset) 4 := by
  let args := stateArguments mode before rd rs1 rs2 offset
  have location : (cellWord before rs1 offset).toNat = cell args := cell_word_nat before rs1 offset
  have aligned := (cell_parts args).2.2.2
  have small := cell_bound args
  have readable := cell_readable before rs1 offset
  unfold readWord
  split
  · rename_i inside
    have region : cell args/65536 < 64 := by
      by_contra outside
      have zero : romBit args = 0 := ite_eq_right outside
      have : romBit args = 1 := inside
      omega
    rw [RV.read_loadView_rom _ _ _ (by change _ ≤ 4194304; rw [location]; omega)]
    have bytes : 4*(cell args/4) = cell args := by omega
    change ROM.wordsRV before (cell args/4) = _
    simp only [ROM.wordsRV,bytes]
    rw [ite_eq_left (show cell args+4 ≤ RV.RAM_END by change _ ≤ 4294967296; omega)]
    rfl
  · rw [state_second_load mode before rd rs1 rs2 offset load]
    have region : 64 ≤ cell args/65536 := by
      by_contra outside
      have one : romBit args = 1 := ite_eq_left (by omega)
      contradiction
    rw [RV.read_loadView_ram _ _ _ (by change 4194304 ≤ _; rw [location]; omega) readable]

theorem state_address_word (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    before.getReg rs1+offset = cellWord before rs1 offset+
      BitVec.ofNat 32 (byteOffset (stateArguments mode before rd rs1 rs2 offset)) := by
  apply BitVec.eq_of_toNat_eq
  have parts : cell (stateArguments mode before rd rs1 rs2 offset)+byteOffset (stateArguments mode before rd rs1 rs2 offset) =
      address (stateArguments mode before rd rs1 rs2 offset) := by
    rw [byte_offset]
    dsimp only [cell]
    omega
  rw [state_address] at parts
  have small := (before.getReg rs1+offset).isLt
  conv_rhs => rw [BitVec.toNat_add,BitVec.toNat_ofNat,cell_word_nat]
  have offsetBound : byteOffset (stateArguments mode before rd rs1 rs2 offset) < 4294967296 := by rw [byte_offset]; omega
  rw [Nat.mod_eq_of_lt offsetBound,← state_cell mode before rd rs1 rs2 offset,parts,Nat.mod_eq_of_lt small]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
