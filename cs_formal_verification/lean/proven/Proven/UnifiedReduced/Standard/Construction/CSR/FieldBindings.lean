module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Bindings

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The existing source constructor interpreted in either captured host field. -/
def logicalWith (profile : Profile) (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (read : Bool) (r : RV.Reg) (response : BitVec 32) :
    Nat → ZMod profile.modulus :=
  if read then assignment profile (parameters before time previous read r) (arguments before r response)
  else (parameters before time previous read r).frame.apply Nop.assignment


/-- Architectural memory columns bind to the common cell scheduler in both hosts. -/
theorem register_columns_field (profile : Profile) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (read : Bool) (r : RV.Reg) (response : BitVec 32)
    (consistent : ∀ reg, (image (.register reg)).2 = before.getReg reg) :
    let regs := registers read r
    let previous := RegisterSchedule.previous image time regs
    ∀ i ∈ RegisterView.columns,
      logicalWith profile before time previous read r response i =
        (RegisterTokens.view image time regs (value read response)).bank i := by
  intro regs previous i member
  have checked : RegisterView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [RegisterView.columns, RegisterView.rawColumns] at member
  all_goals cases read <;> simp [logicalWith, assignment, materialize, symbols, raw, parameters, arguments,
        Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
        Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns, Modular.FrameConstruction.coordinate, Expression.eval,
        Verification.environment, regs, previous, registers, value, RegisterTokens.view, RegisterView.View.bank,
        consistent, RV.State.getReg, Nop.assignment, Clock.encode]


end Airbender.UnifiedReduced.Standard.Construction.CSR
