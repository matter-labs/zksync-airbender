module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Row
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def registers (mode : Mode) (rd rs1 rs2 : RV.Reg) : Fin 3 → RV.Reg :=
  ![mode.firstRegister rs1, mode.secondRegister rs2, rd]

def outputBits (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (result mode before.pc.toNat (arguments before rd rs1 rs2 immediate))

theorem outputBits_nat (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) :
    (outputBits before mode rd rs1 rs2 immediate).toNat =
      result mode before.pc.toNat (arguments before rd rs1 rs2 immediate) := by
  unfold outputBits
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (result_bound mode before.pc.toNat _)

theorem readFirst_arguments (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) :
    readFirst mode (arguments before rd rs1 rs2 immediate) = (before.getReg (mode.firstRegister rs1)).toNat := by
  cases mode <;> rfl

theorem readSecond_arguments (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) :
    readSecond mode (arguments before rd rs1 rs2 immediate) = (before.getReg (mode.secondRegister rs2)).toNat := by
  cases mode <;> rfl

theorem old_arguments (before : RV.State) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) :
    (arguments before rd rs1 rs2 immediate).old = before.getReg rd := rfl

/-- Bind the actual row's memory columns to the architectural register image and
    the predecessors obtained by executing its refreshes in port order. -/
theorem register_columns {p : Nat} [CircuitField p] (before : RV.State)
    (image : Trace.Construction.TimedMemory.Image) (time : Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r) :
    let regs := registers mode rd rs1 rs2
    let previous := Trace.Construction.RegisterSchedule.previous image time regs
    let w := (parameters before time previous mode rd rs1 rs2).frame.apply
      (assignment (p := p) mode before.pc.toNat (arguments before rd rs1 rs2 immediate))
    ∀ i ∈ Trace.Construction.RegisterView.columns,
      w i = (Trace.Construction.RegisterTokens.view image time regs
        (outputBits before mode rd rs1 rs2 immediate)).bank i := by
  intro regs previous w i member
  have checked : Trace.Construction.RegisterView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [Trace.Construction.RegisterView.columns, Trace.Construction.RegisterView.rawColumns] at member
  all_goals first
    | rfl
    | have selectorBound : mode.selector < 28 := by cases mode <;> decide
      simp (disch := omega) [w, previous, regs, registers, parameters, Modular.FrameConstruction.parameters,
        Modular.FrameConstruction.Parameters.frame, Modular.FrameConstruction.Frame.apply,
        assignment, Trace.Construction.RegisterTokens.view,
        Trace.Construction.RegisterView.View.bank, consistent, readFirst_arguments,
        readSecond_arguments, old_arguments, outputBits_nat, Trace.Construction.Clock.encode]; omega

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
