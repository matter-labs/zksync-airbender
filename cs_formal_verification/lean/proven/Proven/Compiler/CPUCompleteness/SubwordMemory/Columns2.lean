module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.State

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem primary_column45 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 45 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 45 := by
  cases store : mode.store
  all_goals simp [unpack,primary,Construction.CellTokens.view,
    Construction.CellView.View.bank,
    Construction.CellView.high,
    ports,store,state_cell,cell_word_nat]

theorem primary_column46 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 46 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 46 := by
  rfl

theorem primary_column47 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 47 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 47 := by
  rfl

theorem primary_column48 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 48 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 48 := by
  rfl

theorem primary_column49 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 49 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 49 := by
  rfl

theorem primary_column50 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 50 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 50 := by
  rfl

theorem primary_column51 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 51 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 51 := by
  rfl

end Airbender.Compiler.CPUCompleteness.SubwordMemory
