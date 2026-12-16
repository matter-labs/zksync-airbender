module
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.Trace.Construction.RegisterEvents
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def ofSteps (time : Nat) (pairs : List (MemoryToken p × MemoryToken p)) : List MemoryAccess :=
  pairs.zipIdx.map fun (pair, offset) => (time + offset, pair.1.address, pair.1.value, pair.2.value)

def imported {p : Nat} (epoch : Nat) (w : Nat → ZMod p) : List MemoryAccess :=
  UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
    (epoch + ((decodeTimestamp w UnifiedReduced.importedConstraintsTraceColumns.initialTime).value + port.clock.offset),
      port.address.code w, port.readCode w, port.writeCode w)

theorem imported_ofSteps {p : Nat} (epoch time : Nat) (w : Nat → ZMod p)
    (clock : (decodeTimestamp w UnifiedReduced.importedConstraintsTraceColumns.initialTime).value = time) :
    imported epoch w = ofSteps (epoch + time)
      (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
        (readToken w port, writeToken UnifiedReduced.importedConstraintsTraceColumns w port)) := by
  simp [imported, ofSteps, UnifiedReduced.importedConstraintsMemoryPorts, clock, readToken, writeToken,
    Nat.add_assoc]

def View.events (epoch : Nat) (view : RegisterView.View) : List MemoryAccess :=
  [Registers.event (epoch + view.time) (view.regs 0) (view.reads 0) (view.reads 0),
   Registers.event (epoch + view.time + 1) (view.regs 1) (view.reads 1) (view.reads 1),
   Registers.event (epoch + view.time + 2) (view.regs 2) (view.reads 2) view.output]

theorem view_ofSteps {p : Nat} (epoch : Nat) (view : RegisterView.View) :
    ofSteps (epoch + view.time) (view.tokens (p := p)) = View.events epoch view := by
  simp [ofSteps, RegisterView.View.tokens, View.events, Registers.event]

theorem clock_value {p : Nat} [CircuitField p] (w : Nat → ZMod p) (view : RegisterView.View)
    (fits : view.time < 524288 * 524288)
    (same : ∀ i ∈ RegisterView.columns, w i = view.bank i) :
    (decodeTimestamp w UnifiedReduced.importedConstraintsTraceColumns.initialTime).value = view.time := by
  change (timeOfPair (w 2, w 3)).value = view.time
  rw [same 2 (by decide), same 3 (by decide)]
  change (timeOfPair (Clock.encode view.time)).value = view.time
  rw [Clock.decode_encode view.time fits]
  exact Nat.mod_add_div view.time 524288

theorem imported_view {p : Nat} [CircuitField p] (epoch : Nat) (w : Nat → ZMod p)
    (view : RegisterView.View) (aligned : view.time % 4 = 0) (fits : view.time < 524288 * 524288)
    (same : ∀ i ∈ RegisterView.columns, w i = view.bank i) :
    imported epoch w = View.events epoch view := by
  rw [imported_ofSteps epoch view.time w (clock_value w view fits same),
    RegisterView.imported_tokens w view aligned same]
  exact view_ofSteps epoch view

/-- The source row's actual register events have the architectural read/write history. -/
theorem history {p : Nat} [CircuitField p] (cells : List Cell) (before : RV.State)
    (image : TimedMemory.Image) (time epoch : Nat) (regs : Fin 3 → RV.Reg) (value : BitVec 32)
    (w : Nat → ZMod p) (consistent : ∀ r, (image (.register r)).2 = before.getReg r)
    (aligned : time % 4 = 0) (fits : time < 524288 * 524288)
    (same : ∀ i ∈ RegisterView.columns, w i = (RegisterTokens.view image time regs value).bank i)
    (inside : ∀ i, Cell.register (regs i) ∈ cells) :
    RVHistory cells (imported epoch w).reverse before (Registers.update before (regs 2) value) := by
  rw [imported_view epoch w (RegisterTokens.view image time regs value) aligned fits same]
  simpa [View.events, RegisterTokens.view, consistent] using
    Registers.history cells before (regs 0) (regs 1) (regs 2) value (epoch + time)
      (inside 0) (inside 1) (inside 2)

end Airbender.Trace.Construction.RegisterEvents
