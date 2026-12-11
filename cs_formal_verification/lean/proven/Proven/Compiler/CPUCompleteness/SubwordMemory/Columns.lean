module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Columns0
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Columns1
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Columns2

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem primary_columns (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    ∀ i ∈ Construction.CellView.columns,
      unpack (primary mode (parameters mode before time history rd rs1 rs2 offset)
        (stateArguments mode before rd rs1 rs2 offset) output) i =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
        (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank i := by
  intro i inside
  have checked : Construction.CellView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i inside)
  interval_cases i
  all_goals norm_num [Construction.CellView.columns,Construction.RegisterView.columns,Construction.RegisterView.rawColumns] at inside
  all_goals first
    | exact primary_column2 mode before time history rd rs1 rs2 offset output
    | exact primary_column3 mode before time history rd rs1 rs2 offset output
    | exact primary_column5 mode before time history rd rs1 rs2 offset output
    | exact primary_column28 mode before time history rd rs1 rs2 offset output
    | exact primary_column29 mode before time history rd rs1 rs2 offset output
    | exact primary_column34 mode before time history rd rs1 rs2 offset output
    | exact primary_column35 mode before time history rd rs1 rs2 offset output
    | exact primary_column36 mode before time history rd rs1 rs2 offset output
    | exact primary_column37 mode before time history rd rs1 rs2 offset output
    | exact primary_column38 mode before time history rd rs1 rs2 offset output
    | exact primary_column39 mode before time history rd rs1 rs2 offset output
    | exact primary_column40 mode before time history rd rs1 rs2 offset output
    | exact primary_column41 mode before time history rd rs1 rs2 offset output
    | exact primary_column42 mode before time history rd rs1 rs2 offset output
    | exact primary_column43 mode before time history rd rs1 rs2 offset output
    | exact primary_column44 mode before time history rd rs1 rs2 offset output
    | exact primary_column45 mode before time history rd rs1 rs2 offset output
    | exact primary_column46 mode before time history rd rs1 rs2 offset output
    | exact primary_column47 mode before time history rd rs1 rs2 offset output
    | exact primary_column48 mode before time history rd rs1 rs2 offset output
    | exact primary_column49 mode before time history rd rs1 rs2 offset output
    | exact primary_column50 mode before time history rd rs1 rs2 offset output
    | exact primary_column51 mode before time history rd rs1 rs2 offset output

theorem state_columns (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) (i : Nat) (inside : i ∈ Construction.CellView.columns) :
    unpack (assignment mode (parameters mode before time history rd rs1 rs2 offset)
      (stateArguments mode before rd rs1 rs2 offset) output) i =
    (Construction.CellTokens.view (AddSub.initialImage before history) time rs1
      (ports mode before rd rs1 rs2 offset 1) (ports mode before rd rs1 rs2 offset 2) output).bank i := by
  rw [unpack_primary mode _ _ output i inside]
  exact primary_columns mode before time history rd rs1 rs2 offset output i inside

end Airbender.Compiler.CPUCompleteness.SubwordMemory
