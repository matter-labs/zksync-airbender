module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Certificate
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Memory
public import Proven.Compiler.CPUCompleteness.AddSub.Arithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def baseArguments (before : RV.State) (rs1 : RV.Reg) (offset : BitVec 32) : Arguments :=
  ⟨before.getReg rs1,offset,0,0⟩

def cellWord (before : RV.State) (rs1 : RV.Reg) (offset : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (cell (baseArguments before rs1 offset))

def ports (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Fin 3 → Cell :=
  ![.register rs1,if mode.store then .register rs2 else .ram (cellWord before rs1 offset),
    if mode.store then .ram (cellWord before rs1 offset) else .register rd]

def stateArguments (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Arguments :=
  ⟨before.getReg rs1,offset,((ports mode before rd rs1 rs2 offset 1).readRV before).getD 0,
    ((ports mode before rd rs1 rs2 offset 2).readRV before).getD 0⟩

def registers (mode : Mode) (rd rs1 rs2 : RV.Reg) : Fin 3 → RV.Reg :=
  ![rs1,if mode.store then rs2 else 0,if mode.store then 0 else rd]

noncomputable def parameters (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Modular.FrameConstruction.Parameters where
  pc := before.pc.toNat
  time := time
  registers := registers mode rd rs1 rs2
  previous := Construction.CellSchedule.previous (AddSub.initialImage before history) time (ports mode before rd rs1 rs2 offset)

theorem state_address (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    address (stateArguments mode before rd rs1 rs2 offset) = (before.getReg rs1+offset).toNat := by
  simp [address,stateArguments,BitVec.toNat_add]

theorem state_cell (mode : Mode) (before : RV.State) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    cell (stateArguments mode before rd rs1 rs2 offset) = cell (baseArguments before rs1 offset) := rfl

theorem cell_word_nat (before : RV.State) (rs1 : RV.Reg) (offset : BitVec 32) :
    (cellWord before rs1 offset).toNat = cell (baseArguments before rs1 offset) := by
  rw [cellWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (cell_bound _)]

theorem cell_word_aligned (before : RV.State) (rs1 : RV.Reg) (offset : BitVec 32) :
    (Cell.ram (cellWord before rs1 offset)).Aligned := by
  change (cellWord before rs1 offset).toNat%4 = 0
  rw [cell_word_nat]
  exact (cell_parts _).2.2.2

theorem parameters_earlier (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) (earlier : ∀ cell, history cell < time) :
    ∀ port, (parameters mode before time history rd rs1 rs2 offset).previous port < time+port.val :=
  Construction.CellSchedule.previous_earlier (AddSub.initialImage before history) time _ earlier

theorem rom_of_writable (args : Arguments) (writable : 4194304 ≤ address args) : romBit args = 0 := by
  have high := (cell_parts args).2.2.1
  have region : ¬cell args/65536 < 64 := by omega
  exact ite_eq_right region

end Airbender.Compiler.CPUCompleteness.SubwordMemory
