module
public import Proven.UnifiedReduced.Modular.FrameConstruction.AllRegisters
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def registers (rd rs1 rs2 : RV.Reg) : Fin 3 → RV.Reg := ![rs1,rs2,rd]

def outputBits (before : RV.State) (op : Opcode) (rd rs1 rs2 : RV.Reg) : BitVec 32 :=
  BitVec.ofNat 32 (Construction.output op (before.getReg rs1) (before.getReg rs2) (before.getReg rd))

theorem outputBits_nat (before : RV.State) (op : Opcode) (rd rs1 rs2 : RV.Reg) :
    (outputBits before op rd rs1 rs2).toNat =
      Construction.output op (before.getReg rs1) (before.getReg rs2) (before.getReg rd) := by
  unfold outputBits
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Construction.output_bound op _ _ _) (by decide))

theorem register_columns {p : Nat} [CircuitField p] (before : RV.State)
    (image : Trace.Construction.TimedMemory.Image) (time : Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r) :
    let regs := registers rd rs1 rs2
    let previous := Trace.Construction.RegisterSchedule.previous image time regs
    let w := (parameters before time previous rd rs1 rs2).frame.apply
      (Construction.assignment (p := p) op (before.getReg rs1) (before.getReg rs2) (before.getReg rd))
    ∀ i ∈ Trace.Construction.RegisterView.columns,
      w i = (Trace.Construction.RegisterTokens.view image time regs (outputBits before op rd rs1 rs2)).bank i := by
  intro regs previous w i member
  have checked : Trace.Construction.RegisterView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [Trace.Construction.RegisterView.columns, Trace.Construction.RegisterView.rawColumns] at member
  all_goals first
    | rfl
    | have selectorBound : op.selector + 1 < 28 := by cases op <;> decide
      simp (disch := omega) [w, previous, regs, registers, parameters, Parameters.frame, Frame.apply,
        Construction.assignment, Trace.Construction.RegisterTokens.view,
        Trace.Construction.RegisterView.View.bank, consistent, outputBits_nat, Trace.Construction.Clock.encode]; omega

end Airbender.UnifiedReduced.Modular.FrameConstruction
