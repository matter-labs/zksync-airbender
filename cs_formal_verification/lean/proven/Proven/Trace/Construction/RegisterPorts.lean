module
public import Proven.UnifiedReduced.Standard.Artifact
public import Human.Helpers.Context.Model

@[expose] public section
namespace Airbender.Trace.Construction.RegisterPorts
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def address (index : Nat) : Nat := Nat.pair 0 (Nat.pair index 0)

def wordCode {p : Nat} (w : Nat → ZMod p) (i : Nat) : Nat := Nat.pair (w i).val (w (i+1)).val

def steps {p : Nat} (w : Nat → ZMod p) : List (MemoryToken p × MemoryToken p) :=
  [(⟨address (w 5).val, (w 34, w 35), wordCode w 36⟩,
    ⟨address (w 5).val, (w 2, w 3), wordCode w 36⟩),
   (⟨address (w 38).val, (w 40, w 41), wordCode w 42⟩,
    ⟨address (w 38).val, (w 2 + 1, w 3), wordCode w 42⟩),
   (⟨address (w 44).val, (w 46, w 47), wordCode w 48⟩,
    ⟨address (w 44).val, (w 2 + 2, w 3), wordCode w 50⟩)]

/-- The imported CPU ports reduce to the actual three register tokens whenever
    neither LW nor SW is selected. No scalar constraints or native witnesses are assumed. -/
theorem imported_steps {p : Nat} [Fact p.Prime] (w : Nat → ZMod p)
    (notLoad : w 28 = 0) (notStore : w 29 = 0) (highSecond : w 39 = 0) (highDest : w 45 = 0) :
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken w port, writeToken UnifiedReduced.importedConstraintsTraceColumns w port)) = steps w := by
  simp [UnifiedReduced.importedConstraintsMemoryPorts, UnifiedReduced.importedConstraintsTraceColumns,
    steps, readToken, writeToken, MemoryAddress.code, MemoryPort.readCode, MemoryPort.writeCode,
    WordColumns.code, WordColumns.evaluate, pairCode, rawPair, address, wordCode,
    notLoad, notStore, highSecond, highDest]

end Airbender.Trace.Construction.RegisterPorts
