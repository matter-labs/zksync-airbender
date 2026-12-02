module
public import Proven.UnifiedReduced.Standard.Construction.Control.Row
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def registers (mode : Mode) (rd rs1 rs2 : RV.Reg) : Fin 3 → RV.Reg := ![mode.firstRegister rs1,mode.secondRegister rs2,mode.destination rd]

theorem readSecond_arguments (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    readSecond mode (arguments before mode rd rs1 rs2 offset) = (before.getReg (mode.secondRegister rs2)).toNat := by
  cases mode <;> rfl

theorem first_arguments (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    readFirst mode (arguments before mode rd rs1 rs2 offset) = (before.getReg (mode.firstRegister rs1)).toNat := by
  cases mode <;> rfl

theorem old_arguments (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    (arguments before mode rd rs1 rs2 offset).old = before.getReg (mode.destination rd) := rfl

theorem output_low (mode : Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (output mode zero s).toNat % 65536 = if discarded mode.family zero then 0 else difference mode s args % 65536 := by
  cases mode <;> cases zero <;> simp [output, discarded, Mode.family, difference]

theorem output_high (mode : Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    (output mode zero s).toNat / 65536 = if discarded mode.family zero then 0 else difference mode s args / 65536 := by
  cases mode <;> cases zero <;> simp [output, discarded, Mode.family, difference]

theorem register_columns (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r) :
    let regs := registers mode rd rs1 rs2
    let previous := RegisterSchedule.previous image time regs
    let w := logical before time previous mode rd rs1 rs2 offset
    ∀ i ∈ RegisterView.columns,
      w i = (RegisterTokens.view image time regs (output mode (zeroDestination mode rd) (parameters before time previous mode rd rs1 rs2))).bank i := by
  intro regs previous w i member
  have low := output_low mode (zeroDestination mode rd) (parameters before time previous mode rd rs1 rs2)
    (arguments before mode rd rs1 rs2 offset)
  have high := output_high mode (zeroDestination mode rd) (parameters before time previous mode rd rs1 rs2)
    (arguments before mode rd rs1 rs2 offset)
  dsimp only [parameters, Modular.FrameConstruction.parameters] at low high
  have checked : RegisterView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [RegisterView.columns, RegisterView.rawColumns] at member
  all_goals first
    | rfl
    | simp [w, regs, logical, assignment, materialize, symbols, Comparison.symbols, parameters,
        Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
        Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns,
        Arithmetic.v, Expression.eval, Verification.environment, raw, cleanFrame,
        registers, RegisterTokens.view, RegisterView.View.bank, first_arguments, old_arguments,
        readSecond_arguments, consistent, low, high, apply_ite, Clock.encode]

  all_goals split <;> simp_all

end Airbender.UnifiedReduced.Standard.Construction.Control
