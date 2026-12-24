module
public import Proven.UnifiedReduced.Standard.Construction.Memory.CellBindings

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The existing source constructor interpreted in either captured host field. -/
def logicalWith (profile : Profile) (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) (offset memoryWord : BitVec 32) : Nat → ZMod profile.modulus :=
  assignment profile store (Trace.ROM.wordsRV before) (parameters before time previous store rd rs1 rs2)
    (arguments before store rd rs1 rs2 offset memoryWord)


/-- Architectural memory columns bind to the common cell scheduler in both hosts. -/
theorem cell_columns_field (profile : Profile) (cells : List Trace.Cell) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (consistent : CellUpdate.Consistent cells before image)
    (inside : ∀ i, ports before store rd rs1 rs2 offset i ∈ cells) :
    let previous := CellSchedule.previous image time (ports before store rd rs1 rs2 offset)
    let w := logicalWith profile before time previous store rd rs1 rs2 offset (memoryWord before image rs1 offset)
    let value := output profile store (Trace.ROM.wordsRV before)
      (arguments before store rd rs1 rs2 offset (memoryWord before image rs1 offset))
    ∀ i ∈ CellView.columns, w i = (CellTokens.view image time rs1
      (secondCell before store rs1 rs2 offset) (thirdCell before store rd rs1 offset) value).bank i := by
  intro previous w value i member
  have firstRead : (image (.register rs1)).2 = before.getReg rs1 := by
    have read := consistent (.register rs1) (inside 0)
    exact (Option.some.inj read).symm
  cases store
  · have oldRead : (image (.register rd)).2 = before.getReg rd := by
      have read := consistent (.register rd) (inside 2)
      exact (Option.some.inj read).symm
    have checked : CellView.columns.all (fun i => decide (i < 52)) = true := by decide
    have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
    interval_cases i
    all_goals norm_num [CellView.columns, RegisterView.columns, RegisterView.rawColumns] at member
    all_goals first
      | rfl
      | simp [w, logicalWith, assignment, materialize, symbols, raw, parameters, arguments,
          Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
          Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns, Arithmetic.v,
          Expression.eval, Verification.environment, CellTokens.view, CellView.View.bank, CellView.space, CellView.high, firstRead, oldRead, secondCell, thirdCell, memoryWord,
          value, Clock.encode]
  · have secondRead : (image (.register rs2)).2 = before.getReg rs2 := by
      have read := consistent (.register rs2) (inside 1)
      exact (Option.some.inj read).symm
    have checked : CellView.columns.all (fun i => decide (i < 52)) = true := by decide
    have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
    interval_cases i
    all_goals norm_num [CellView.columns, RegisterView.columns, RegisterView.rawColumns] at member
    all_goals first
      | rfl
      | simp [w, logicalWith, assignment, materialize, symbols, raw, parameters, arguments,
          Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
          Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns, Arithmetic.v,
          Expression.eval, Verification.environment, CellTokens.view, CellView.View.bank, CellView.space, CellView.high, firstRead, secondRead, secondCell, thirdCell, memoryWord,
          value, Clock.encode]


end Airbender.UnifiedReduced.Standard.Construction.Memory
