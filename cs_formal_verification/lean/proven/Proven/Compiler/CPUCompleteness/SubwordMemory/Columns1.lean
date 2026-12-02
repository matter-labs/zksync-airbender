module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.State

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem primary_column37 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 37 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 37 := by
  rfl

theorem primary_column38 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 38 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 38 := by
  cases store : mode.store
  all_goals simp [unpack,primary,parameters,registers,Construction.CellTokens.view,
    Construction.CellView.View.bank,Modular.FrameConstruction.Parameters.frame,
    Construction.CellView.low,
    ports,store,state_cell,cell_word_nat]

theorem primary_column39 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 39 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 39 := by
  cases store : mode.store
  all_goals simp [unpack,primary,Construction.CellTokens.view,
    Construction.CellView.View.bank,
    Construction.CellView.high,
    ports,store,state_cell,cell_word_nat]

theorem primary_column40 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 40 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 40 := by
  rfl

theorem primary_column41 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 41 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 41 := by
  rfl

theorem primary_column42 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 42 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 42 := by
  rfl

theorem primary_column43 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 43 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 43 := by
  rfl

theorem primary_column44 (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) 44 =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank 44 := by
  cases store : mode.store
  all_goals simp [unpack,primary,parameters,registers,Construction.CellTokens.view,
    Construction.CellView.View.bank,Modular.FrameConstruction.Parameters.frame,
    Construction.CellView.low,
    ports,store,state_cell,cell_word_nat]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
