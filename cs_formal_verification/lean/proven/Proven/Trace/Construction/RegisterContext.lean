module
public import Proven.Trace.Construction.RegisterBounds
public import Proven.Final.Circuits.UnifiedReduced.Proth120Execution

@[expose] public section
namespace Airbender.Trace.Construction.RegisterContext
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Build the local soundness context from the executed register schedule. -/
theorem context (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (time epoch : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32)
    (w : Nat → ZMod proth120Modulus)
    (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (same : ∀ i ∈ RegisterView.columns, w i = (RegisterTokens.view image time regs value).bank i)
    (inside : ∀ i, Cell.register (regs i) ∈ cells)
    (cellsAligned : ∀ c ∈ cells, c.Aligned)
    (fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ Proth120.romEnd)
    (active : w 4 = 1) :
    Proth120.RowContext cells epoch w before (Registers.update before (regs 2) value) := by
  refine ⟨active, fetch, RegisterView.bounded w _ same, cellsAligned, ?_⟩
  exact RegisterEvents.history cells before image time epoch regs value w consistent aligned fits same inside

/-- Once the constructed row satisfies its source assertions, local soundness and
    determinism identify its update with the given architectural execution step. -/
theorem agreement (cells : List Cell) (epoch : Nat) (w : Nat → ZMod proth120Modulus)
    (before guessed after : RV.State) (inputs : Proth120.RowInputs cells epoch w before guessed)
    (stepped : Proth120.step before = some after) :
    RV.Same after {guessed with pc :=
      (Arithmetic.Word.mk (w 30).val (w 31).val).toBitVec} := by
  obtain ⟨next, step, same⟩ := Proth120.row_soundness cells epoch w before guessed inputs
  rw [stepped] at step
  obtain rfl := Option.some.inj step
  exact same

end Airbender.Trace.Construction.RegisterContext
