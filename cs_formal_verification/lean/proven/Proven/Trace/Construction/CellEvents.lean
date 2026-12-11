module
public import Proven.Trace.Construction.CellTokens
public import Proven.Trace.Construction.CellHistory
public import Proven.Trace.Construction.RegisterEvents

@[expose] public section
namespace Airbender.Trace.Construction.CellEvents
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

abbrev ofSteps {p : Nat} := RegisterEvents.ofSteps (p := p)
abbrev imported {p : Nat} := RegisterEvents.imported (p := p)

def View.events (epoch : Nat) (view : CellView.View) : List MemoryAccess :=
  [CellHistory.event (epoch + view.time) (view.ports 0) (view.reads 0) (view.reads 0),
   CellHistory.event (epoch + view.time + 1) (view.ports 1) (view.reads 1) (view.reads 1),
   CellHistory.event (epoch + view.time + 2) (view.ports 2) (view.reads 2) view.output]

theorem view_ofSteps {p : Nat} (epoch : Nat) (view : CellView.View) :
    ofSteps (epoch + view.time) (view.tokens (p := p)) = View.events epoch view := by
  simp [ofSteps, RegisterEvents.ofSteps, CellView.View.tokens, View.events, CellHistory.event]

theorem clock_value {p : Nat} [CircuitField p] (w : Nat → ZMod p) (view : CellView.View)
    (fits : view.time < 524288 * 524288)
    (same : ∀ i ∈ CellView.columns, w i = view.bank i) :
    (decodeTimestamp w UnifiedReduced.importedConstraintsTraceColumns.initialTime).value = view.time := by
  change (timeOfPair (w 2, w 3)).value = view.time
  rw [same 2 (by decide), same 3 (by decide)]
  change (timeOfPair (Clock.encode view.time)).value = view.time
  rw [Clock.decode_encode view.time fits]
  exact Nat.mod_add_div view.time 524288

theorem imported_view {p : Nat} [CircuitField p] (epoch : Nat) (w : Nat → ZMod p)
    (view : CellView.View) (aligned : view.time % 4 = 0) (fits : view.time < 524288 * 524288)
    (same : ∀ i ∈ CellView.columns, w i = view.bank i) :
    imported epoch w = View.events epoch view := by
  unfold imported
  rw [RegisterEvents.imported_ofSteps epoch view.time w (clock_value w view fits same),
    CellView.imported_tokens w view aligned same]
  exact view_ofSteps epoch view

/-- The actual three ports have a constructed architectural history for any
    tracked aligned register/RAM cells, including aliased accesses. -/
theorem history {p : Nat} [CircuitField p] (cells : List Cell) (before : RV.State)
    (image : TimedMemory.Image) (time epoch : Nat) (first : RV.Reg) (second third : Cell) (value : BitVec 32)
    (w : Nat → ZMod p) (consistent : CellUpdate.Consistent cells before image)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (same : ∀ i ∈ CellView.columns, w i = (CellTokens.view image time first second third value).bank i)
    (inside : ∀ i : Fin 3, (![.register first,second,third] : Fin 3 → Cell) i ∈ cells) :
    RVHistory cells (imported epoch w).reverse before (CellUpdate.update before third value) := by
  rw [imported_view epoch w (CellTokens.view image time first second third value) aligned fits same]
  simpa [View.events, CellTokens.view, CellView.View.ports] using
    CellHistory.history cells before ![.register first,second,third] (fun i => (image (![.register first,second,third] i)).2)
      value (epoch + time) inside (fun i => consistent _ (inside i))

end Airbender.Trace.Construction.CellEvents
