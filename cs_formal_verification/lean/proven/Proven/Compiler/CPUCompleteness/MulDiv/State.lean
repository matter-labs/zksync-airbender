module
public import Proven.Compiler.CPUCompleteness.MulDiv.Memory
public import Proven.Compiler.CPUCompleteness.MulDiv.Result
public import Proven.Compiler.CPUCompleteness.AddSub.Arithmetic

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def stateArguments (before : RV.State) (rd rs1 rs2 : RV.Reg) : Arguments :=
  ⟨before.getReg rs1,before.getReg rs2,before.getReg rd⟩

def ports (rd rs1 rs2 : RV.Reg) : Fin 3 → Cell := ![.register rs1,.register rs2,.register rd]

noncomputable def parameters (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) : Modular.FrameConstruction.Parameters where
  pc := before.pc.toNat
  time := time
  registers := ![rs1,rs2,rd]
  previous := Construction.CellSchedule.previous (AddSub.initialImage before history) time (ports rd rs1 rs2)

theorem parameters_earlier (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (earlier : ∀ cell, history cell < time) :
    ∀ port, (parameters before time history rd rs1 rs2).previous port < time+port.val :=
  Construction.CellSchedule.previous_earlier (AddSub.initialImage before history) time _ earlier

theorem output_limbs (mode : Mode) (args : Arguments) :
    (output mode args).toBitVec.toNat%65536 = (output mode args).lo ∧
    (output mode args).toBitVec.toNat/65536 = (output mode args).hi := by
  have bound := output_bound mode args
  have encoded := Word.toBitVec_toNat bound
  dsimp only [Word.value,Word.Bounded,limbBase] at *
  constructor <;> omega

theorem state_columns (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (i : Nat) (inside : i ∈ Construction.CellView.columns) :
    unpack (assignment mode (parameters before time history rd rs1 rs2) (stateArguments before rd rs1 rs2)) i =
      (Construction.CellTokens.view (AddSub.initialImage before history) time rs1 (.register rs2) (.register rd)
        (output mode (stateArguments before rd rs1 rs2)).toBitVec).bank i := by
  rw [unpack_primary mode _ _ i inside]
  by_cases low : i = 50
  · subst i
    exact congrArg (fun n : Nat => (n : F)) (output_limbs mode (stateArguments before rd rs1 rs2)).1.symm
  · by_cases high : i = 51
    · subst i
      exact congrArg (fun n : Nat => (n : F)) (output_limbs mode (stateArguments before rd rs1 rs2)).2.symm
    · have checked : Construction.CellView.columns.all (fun i => decide (i < 52)) = true := by decide
      have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i inside)
      interval_cases i
      all_goals norm_num [Construction.CellView.columns,Construction.RegisterView.columns,Construction.RegisterView.rawColumns] at inside
      all_goals norm_num at low
      all_goals norm_num at high
      all_goals rfl

end Airbender.Compiler.CPUCompleteness.MulDiv
