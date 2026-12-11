module
public import Human.Compiler.InitsTeardownsCompleteness
public import Proven.InitsTeardowns.Native.Standalone
public import Proven.Compiler.Lookups.Tables.Common
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Airbender.InitsTeardowns.Native.Completeness
open Trace Arithmetic Compiler Compiler.NativeArithmetic Native.Proofs
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
variable {E : Type} [CommRing E]

def factor (challenges : NativeMemory.Challenges E) (physical : GKRAddress → F) (terminal : Bool) (set : Nat) : E :=
  challenges.memory.additive + challenges.embed 1 +
    challenges.memory.weights 0*challenges.embed (physical (.VirtualSetup .InitsAndTeardownsLow)) +
    challenges.memory.weights 1*(challenges.embed (physical (.VirtualSetup .InitsAndTeardownsHigh)) +
      challenges.embed (((challenges.memory.windows set <<< 10)%2^32 : Nat) : F)) +
    (if terminal then
      challenges.memory.weights 2*challenges.column physical (4*set+2) +
      challenges.memory.weights 3*challenges.column physical (4*set+3) +
      challenges.memory.weights 4*challenges.column physical (4*set) +
      challenges.memory.weights 5*challenges.column physical (4*set+1) else 0)

def pair (challenges : NativeMemory.Challenges E) (physical : GKRAddress → F) (terminal : Bool) (set : Nat) : E :=
  factor challenges physical terminal set*factor challenges physical terminal (set+1)

def four (challenges : NativeMemory.Challenges E) (physical : GKRAddress → F) (terminal : Bool) (set : Nat) : E :=
  pair challenges physical terminal set*pair challenges physical terminal (set+2)

def eight (challenges : NativeMemory.Challenges E) (physical : GKRAddress → F) (terminal : Bool) : E :=
  four challenges physical terminal 0*four challenges physical terminal 4

def values (challenges : NativeMemory.Challenges E) (physical : GKRAddress → F) : GKRAddress → E
  | .InnerLayer 1 0 => pair challenges physical false 0
  | .InnerLayer 1 1 => pair challenges physical true 0
  | .InnerLayer 1 2 => pair challenges physical false 2
  | .InnerLayer 1 3 => pair challenges physical true 2
  | .InnerLayer 1 4 => pair challenges physical false 4
  | .InnerLayer 1 5 => pair challenges physical true 4
  | .InnerLayer 1 6 => pair challenges physical false 6
  | .InnerLayer 1 7 => pair challenges physical true 6
  | .InnerLayer 2 0 => four challenges physical true 0
  | .InnerLayer 2 1 => four challenges physical true 4
  | .InnerLayer 2 2 => four challenges physical false 0
  | .InnerLayer 2 3 => four challenges physical false 4
  | .InnerLayer 3 0 => eight challenges physical true
  | .InnerLayer 3 1 => eight challenges physical false
  | _ => 0

/-- Every actual gate, including the two public output producers, has its native meaning. -/
theorem gate (challenges : NativeMemory.Challenges E) (physical : GKRAddress → F) (i : Fin 14) :
    let relation := (compiledRelations importedLayoutCircuit)[i.val]'(by change i.val < 14; exact i.isLt)
    NativeMemory.InitializationGateHolds 10 challenges physical (values challenges physical) relation ∧
    NativeMemory.GateHolds challenges physical (values challenges physical) relation ∧
    NativeArithmetic.GateHolds relation physical := by
  fin_cases i
  · change (∃ left right, some (factor challenges physical false 0) = some left ∧
      some (factor challenges physical false 1) = some right ∧
      values challenges physical (.InnerLayer 1 0) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · change (∃ left right, some (factor challenges physical true 0) = some left ∧
      some (factor challenges physical true 1) = some right ∧
      values challenges physical (.InnerLayer 1 1) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · change (∃ left right, some (factor challenges physical false 2) = some left ∧
      some (factor challenges physical false 3) = some right ∧
      values challenges physical (.InnerLayer 1 2) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · change (∃ left right, some (factor challenges physical true 2) = some left ∧
      some (factor challenges physical true 3) = some right ∧
      values challenges physical (.InnerLayer 1 3) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · change (∃ left right, some (factor challenges physical false 4) = some left ∧
      some (factor challenges physical false 5) = some right ∧
      values challenges physical (.InnerLayer 1 4) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · change (∃ left right, some (factor challenges physical true 4) = some left ∧
      some (factor challenges physical true 5) = some right ∧
      values challenges physical (.InnerLayer 1 5) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · change (∃ left right, some (factor challenges physical false 6) = some left ∧
      some (factor challenges physical false 7) = some right ∧
      values challenges physical (.InnerLayer 1 6) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · change (∃ left right, some (factor challenges physical true 6) = some left ∧
      some (factor challenges physical true 7) = some right ∧
      values challenges physical (.InnerLayer 1 7) = left*right) ∧ True ∧ True
    exact ⟨⟨_,_,rfl,rfl,rfl⟩,True.intro,True.intro⟩
  · exact ⟨rfl,rfl,True.intro⟩
  · exact ⟨rfl,rfl,True.intro⟩
  · exact ⟨rfl,rfl,True.intro⟩
  · exact ⟨rfl,rfl,True.intro⟩
  · exact ⟨rfl,rfl,True.intro⟩
  · exact ⟨rfl,rfl,True.intro⟩

theorem member_relation {circuit : Circuit} {layer : GKRLayerDescription} (inside : layer ∈ circuit.layers)
    {gate : GateArtifacts} (present : gate ∈ layer.gates ++ layer.gates_with_external_connections) :
    gate.enforced_relation ∈ compiledRelations circuit := by
  apply List.mem_map.mpr
  refine ⟨gate,?_,rfl⟩
  simp only [Extract.allGates,Array.toList_flatMap,List.mem_flatMap]
  exact ⟨layer,by simpa using inside,by simpa using present⟩

theorem caches_empty (layer : GKRLayerDescription) (inside : layer ∈ importedLayoutCircuit.layers) :
    layer.cached_relations = #[] := by
  obtain ⟨i,bound,rfl⟩ := Array.mem_iff_getElem.mp inside
  change i < 3 at bound
  interval_cases i <;> rfl

theorem native (challenges : NativeMemory.Challenges E) (physical : GKRAddress → F) :
    NativeMemory.InitializationHolds importedLayoutCircuit importedLayout challenges physical (values challenges physical) ∧
    NativeMemory.Holds importedLayoutCircuit challenges physical (values challenges physical) ∧
    NativeArithmetic.Holds importedLayoutCircuit physical := by
  have gates : ∀ layer ∈ importedLayoutCircuit.layers,
      ∀ g ∈ layer.gates ++ layer.gates_with_external_connections,
      NativeMemory.InitializationGateHolds 10 challenges physical (values challenges physical) g.enforced_relation ∧
      NativeMemory.GateHolds challenges physical (values challenges physical) g.enforced_relation ∧
      NativeArithmetic.GateHolds g.enforced_relation physical := by
    intro layer inside g present
    obtain ⟨i,bound,same⟩ := List.mem_iff_getElem.mp (member_relation inside present)
    change i < 14 at bound
    exact same ▸ gate challenges physical ⟨i,bound⟩
  refine ⟨?_,?_,?_⟩
  · intro layer inside g present
    exact (gates layer inside g present).1
  · intro layer inside
    constructor
    · intro entry present
      rw [caches_empty layer inside] at present
      simp at present
    · intro g present
      exact (gates layer inside g present).2.1
  · intro layer inside
    constructor
    · intro entry present
      rw [caches_empty layer inside] at present
      simp at present
    · intro g present
      exact (gates layer inside g present).2.2

theorem no_queries : NativeLookups.queryLocators importedLayoutCircuit = .ok [] := by kernel_rfl

theorem table_sides : NativeLookups.TableSidesRead importedLayoutCircuit :=
  NativeLookups.Proofs.Tables.tableSidesRead_of importedLayoutCircuit []
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

end Airbender.InitsTeardowns.Native.Completeness
