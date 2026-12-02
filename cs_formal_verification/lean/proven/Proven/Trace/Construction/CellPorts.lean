module
public import Proven.Trace.Construction.RegisterPorts

@[expose] public section
namespace Airbender.Trace.Construction.CellPorts
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

abbrev wordCode {p : Nat} (w : Nat → ZMod p) (i : Nat) : Nat := RegisterPorts.wordCode w i

def address {p : Nat} (w : Nat → ZMod p) (selector low high : Nat) : Nat :=
  Nat.pair (w selector).val (Nat.pair (w low).val (w high).val)

def steps {p : Nat} (w : Nat → ZMod p) : List (MemoryToken p × MemoryToken p) :=
  [(⟨RegisterPorts.address (w 5).val, (w 34, w 35), wordCode w 36⟩,
    ⟨RegisterPorts.address (w 5).val, (w 2, w 3), wordCode w 36⟩),
   (⟨address w 28 38 39, (w 40, w 41), wordCode w 42⟩,
    ⟨address w 28 38 39, (w 2 + 1, w 3), wordCode w 42⟩),
   (⟨address w 29 44 45, (w 46, w 47), wordCode w 48⟩,
    ⟨address w 29 44 45, (w 2 + 2, w 3), wordCode w 50⟩)]

/-- All three source ports, including the two register/RAM selectors, reduce to
    the actual captured memory interface without any acceptance premise. -/
theorem imported_steps {p : Nat} [Fact p.Prime] (w : Nat → ZMod p) :
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken w port, writeToken UnifiedReduced.importedConstraintsTraceColumns w port)) = steps w := by
  simp [UnifiedReduced.importedConstraintsMemoryPorts, UnifiedReduced.importedConstraintsTraceColumns,
    steps, readToken, writeToken, MemoryAddress.code, MemoryPort.readCode, MemoryPort.writeCode,
    WordColumns.code, WordColumns.evaluate, pairCode, rawPair, address, wordCode, RegisterPorts.wordCode, RegisterPorts.address]

end Airbender.Trace.Construction.CellPorts
