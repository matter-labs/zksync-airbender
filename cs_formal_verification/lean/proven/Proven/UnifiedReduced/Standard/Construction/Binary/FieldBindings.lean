module
public import Proven.UnifiedReduced.Standard.Construction.Binary.RegisterBindings

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The existing source constructor interpreted in either captured host field. -/
def logicalWith (profile : Profile) (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) : Nat → ZMod profile.modulus :=
  assignment profile mode (parameters before time previous rd rs1 rs2) (arguments before rd rs1 rs2)


/-- Architectural memory columns bind to the common cell scheduler in both hosts. -/
theorem register_columns_field (profile : Profile) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r) :
    let regs := registers rd rs1 rs2
    let previous := RegisterSchedule.previous image time regs
    let w := logicalWith profile before time previous mode rd rs1 rs2
    ∀ i ∈ RegisterView.columns,
      w i = (RegisterTokens.view image time regs (output mode (arguments before rd rs1 rs2))).bank i := by
  intro regs previous w i member
  have checked : RegisterView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [RegisterView.columns, RegisterView.rawColumns] at member
  all_goals first
    | rfl
    | simp [w, regs, logicalWith, assignment, Bytes.materialize, Bytes.symbols, parameters,
        Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
        Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns,
        Arithmetic.v, Expression.eval,
        Verification.environment, raw, registers, RegisterTokens.view, RegisterView.View.bank,
        arguments, consistent, output_limbs, Clock.encode]


end Airbender.UnifiedReduced.Standard.Construction.Binary
