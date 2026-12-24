module
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem register_columns {p : Nat} [CircuitField p] (before : RV.State)
    (image : Trace.Construction.TimedMemory.Image) (time : Nat)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r) :
    let regs := fun _ : Fin 3 => (0 : RV.Reg)
    let previous := Trace.Construction.RegisterSchedule.previous image time regs
    let w := (parameters before time previous).frame.apply (assignment (p := p))
    ∀ i ∈ Trace.Construction.RegisterView.columns,
      w i = (Trace.Construction.RegisterTokens.view image time regs 0).bank i := by
  intro regs previous w i member
  have checked : Trace.Construction.RegisterView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [Trace.Construction.RegisterView.columns, Trace.Construction.RegisterView.rawColumns] at member
  all_goals simp [w, previous, regs, parameters, Modular.FrameConstruction.parameters,
    Modular.FrameConstruction.Parameters.frame, Modular.FrameConstruction.Frame.apply, assignment,
    Trace.Construction.RegisterTokens.view, Trace.Construction.RegisterView.View.bank, consistent,
    RV.State.getReg, Trace.Construction.Clock.encode]

end Airbender.UnifiedReduced.Standard.Construction.Nop
