module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Row
public import Proven.Trace.Construction.CellRow

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def addressWord (before : RV.State) (rs1 : RV.Reg) (offset : BitVec 32) : BitVec 32 := before.getReg rs1 + offset

def secondCell (before : RV.State) (store : Bool) (rs1 rs2 : RV.Reg) (offset : BitVec 32) : Trace.Cell :=
  if store then .register rs2 else .ram (addressWord before rs1 offset)

def thirdCell (before : RV.State) (store : Bool) (rd rs1 : RV.Reg) (offset : BitVec 32) : Trace.Cell :=
  if store then .ram (addressWord before rs1 offset) else .register rd

def ports (before : RV.State) (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Fin 3 → Trace.Cell :=
  ![.register rs1, secondCell before store rs1 rs2 offset, thirdCell before store rd rs1 offset]

def memoryWord (before : RV.State) (image : TimedMemory.Image) (rs1 : RV.Reg) (offset : BitVec 32) : BitVec 32 :=
  (image (.ram (addressWord before rs1 offset))).2

theorem address_arguments (before : RV.State) (store : Bool) (rd rs1 rs2 : RV.Reg) (offset word : BitVec 32) :
    address (arguments before store rd rs1 rs2 offset word) = (addressWord before rs1 offset).toNat := rfl

theorem cell_columns (cells : List Trace.Cell) (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (consistent : CellUpdate.Consistent cells before image)
    (inside : ∀ i, ports before store rd rs1 rs2 offset i ∈ cells) :
    let previous := CellSchedule.previous image time (ports before store rd rs1 rs2 offset)
    let w := logical before time previous store rd rs1 rs2 offset (memoryWord before image rs1 offset)
    let value := output .proth120 store (Trace.ROM.wordsRV before)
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
      | simp [w, logical, assignment, materialize, symbols, raw, parameters, arguments,
          Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
          Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns, Arithmetic.v,
          Expression.eval, Verification.environment, CellTokens.view, CellView.View.bank, firstRead, oldRead, secondCell, thirdCell, memoryWord,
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
      | simp [w, logical, assignment, materialize, symbols, raw, parameters, arguments,
          Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
          Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns, Arithmetic.v,
          Expression.eval, Verification.environment, CellTokens.view, CellView.View.bank, firstRead, secondRead, secondCell, thirdCell, memoryWord,
          value, Clock.encode]

end Airbender.UnifiedReduced.Standard.Construction.Memory
