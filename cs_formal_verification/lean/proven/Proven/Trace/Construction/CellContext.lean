module
public import Proven.Trace.Construction.CellBounds
public import Proven.Final.Circuits.UnifiedReduced.Proth120Execution

@[expose] public section
namespace Airbender.Trace.Construction.CellContext
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Build the local soundness context from the executed cell schedule. -/
theorem context (cells : List Cell) (before : RV.State) (image : TimedMemory.Image)
    (time epoch : Nat) (first : RV.Reg) (second third : Cell) (value : BitVec 32)
    (w : Nat → ZMod proth120Modulus)
    (consistent : CellUpdate.Consistent cells before image)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (same : ∀ i ∈ CellView.columns, w i = (CellTokens.view image time first second third value).bank i)
    (inside : ∀ i : Fin 3, (![.register first,second,third] : Fin 3 → Cell) i ∈ cells)
    (cellsAligned : ∀ c ∈ cells, c.Aligned)
    (fetch : before.pc.toNat % 4 = 0 ∧ before.pc.toNat + 4 ≤ Proth120.romEnd)
    (active : w 4 = 1) :
    Proth120.RowContext cells epoch w before (CellUpdate.update before third value) := by
  refine ⟨active, fetch, CellView.bounded w _ same, cellsAligned, ?_⟩
  exact CellEvents.history cells before image time epoch first second third value w consistent aligned fits same inside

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

end Airbender.Trace.Construction.CellContext
