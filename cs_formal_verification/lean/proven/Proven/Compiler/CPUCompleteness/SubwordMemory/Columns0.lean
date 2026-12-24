module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.State

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem primary_column2 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 2 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 2 := by
  rfl

theorem primary_column3 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 3 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 3 := by
  rfl

theorem primary_column5 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 5 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 5 := by
  rfl

theorem primary_column28 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 28 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 28 := by
  cases store : mode.store
  all_goals simp [unpack,primary,Construction.CellTokens.view,
    Construction.CellView.View.bank,
    Construction.CellView.space,
    ports,store]

theorem primary_column29 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 29 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 29 := by
  cases store : mode.store
  all_goals simp [unpack,primary,Construction.CellTokens.view,
    Construction.CellView.View.bank,
    Construction.CellView.space,
    ports,store]

theorem primary_column34 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 34 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 34 := by
  rfl

theorem primary_column35 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 35 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 35 := by
  rfl

theorem primary_column36 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 36 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 36 := by
  rfl

end Airbender.Compiler.CPUCompleteness.SubwordMemory
