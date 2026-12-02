module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Row
public import Proven.Trace.Construction.CellRegisters

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def registers (read : Bool) (r : RV.Reg) : Fin 3 → RV.Reg := ![0,0,if read then r else 0]
def value (read : Bool) (response : BitVec 32) : BitVec 32 := if read then response else 0

theorem register_columns (before : RV.State) (image : TimedMemory.Image) (time : Nat)
    (read : Bool) (r : RV.Reg) (response : BitVec 32)
    (consistent : ∀ reg, (image (.register reg)).2 = before.getReg reg) :
    let regs := registers read r
    let previous := RegisterSchedule.previous image time regs
    ∀ i ∈ RegisterView.columns,
      logical before time previous read r response i =
        (RegisterTokens.view image time regs (value read response)).bank i := by
  intro regs previous i member
  have checked : RegisterView.columns.all (fun i => decide (i < 52)) = true := by decide
  have bound : i < 52 := of_decide_eq_true (List.all_eq_true.mp checked i member)
  interval_cases i
  all_goals norm_num [RegisterView.columns, RegisterView.rawColumns] at member
  all_goals cases read <;> simp [logical, assignment, materialize, symbols, raw, parameters, arguments,
        Modular.FrameConstruction.parameters, Modular.FrameConstruction.Parameters.frame,
        Modular.FrameConstruction.Frame.apply, Modular.FrameConstruction.columns, Modular.FrameConstruction.coordinate, Expression.eval,
        Verification.environment, regs, previous, registers, value, RegisterTokens.view, RegisterView.View.bank,
        consistent, RV.State.getReg, Nop.assignment, Clock.encode]

theorem response_matches (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (read : Bool) (r : RV.Reg) (response : BitVec 32)
    (head : read = true → before.input.head? = some response) :
    Proth120.CSRResponse (logical before time previous read r response) before read := by
  cases read
  · intro impossible
    cases impossible
  · intro _
    change before.input.head? = some (WordEncoding.word (p := proth120Modulus) response.toNat).toBitVec
    rw [WordEncoding.ofBitVec response, Airbender.Arithmetic.Word.ofBitVec_roundtrip]
    exact head rfl

end Airbender.UnifiedReduced.Standard.Construction.CSR
