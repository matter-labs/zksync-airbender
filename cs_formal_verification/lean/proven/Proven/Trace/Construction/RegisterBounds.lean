module
public import Proven.Trace.Construction.RegisterEvents
public import Human.Circuits.UnifiedReduced.Modular

@[expose] public section
namespace Airbender.Trace.Construction.RegisterView
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- The three architectural register reads are bounded native words. -/
theorem bounded {p : Nat} [CircuitField p] (w : Nat → ZMod p) (view : View)
    (same : ∀ i ∈ columns, w i = view.bank i) :
    (UnifiedReduced.Modular.wordAt w 36).Bounded ∧
    (UnifiedReduced.Modular.wordAt w 42).Bounded ∧
    (UnifiedReduced.Modular.wordAt w 48).Bounded := by
  have first : UnifiedReduced.Modular.wordAt w 36 = Arithmetic.Word.ofBitVec (view.reads 0) := by
    dsimp only [UnifiedReduced.Modular.wordAt]
    rw [same 36 (by decide), same 37 (by decide)]
    exact WordEncoding.ofBitVec _
  have second : UnifiedReduced.Modular.wordAt w 42 = Arithmetic.Word.ofBitVec (view.reads 1) := by
    dsimp only [UnifiedReduced.Modular.wordAt]
    rw [same 42 (by decide), same 43 (by decide)]
    exact WordEncoding.ofBitVec _
  have old : UnifiedReduced.Modular.wordAt w 48 = Arithmetic.Word.ofBitVec (view.reads 2) := by
    dsimp only [UnifiedReduced.Modular.wordAt]
    rw [same 48 (by decide), same 49 (by decide)]
    exact WordEncoding.ofBitVec _
  rw [first, second, old]
  exact ⟨Arithmetic.Word.ofBitVec_bound _, Arithmetic.Word.ofBitVec_bound _, Arithmetic.Word.ofBitVec_bound _⟩

end Airbender.Trace.Construction.RegisterView
