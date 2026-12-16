module
public import Human.Trace.UnifiedReduced.Proth120Completeness
public import Proven.UnifiedReduced.Proth120.InlineDomain
public import Proven.Trace.Construction.CellCSRWitness

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.CompletenessWitness
open Trace InitsTeardowns Trace.Construction
set_option warningAsError true
set_option maxRecDepth 32768

def cells : List Cell := registerCells ++ windowCells importedLayout [0,1]

private theorem bounded : ∀ top ∈ ([0,1] : List Nat), top < 256 := by
  intro top member
  rcases List.mem_cons.mp member with rfl | member
  · decide
  · obtain rfl := List.mem_singleton.mp member
    decide

private theorem cells_aligned : ∀ c ∈ cells, c.Aligned := by
  intro c member
  change c ∈ registerCells ++ windowCells importedLayout [0,1] at member
  rcases List.mem_append.mp member with registers | windows
  · obtain ⟨index,_,rfl⟩ := List.mem_map.mp registers
    trivial
  · obtain ⟨top,present,member⟩ := List.mem_flatMap.mp windows
    obtain ⟨position,inside,rfl⟩ := List.mem_map.mp member
    exact InlineBoot.aligned (bounded top present) (List.mem_range.mp inside)

theorem admissible : ExecutionAdmissible cells CellRow.CSRWitness.before 1 := by
  refine ⟨InlineBoot.cells_nodup (by decide) bounded,cells_aligned,?_,by decide,by decide,?_,?_,?_⟩
  · intro r
    change Cell.register r ∈ registerCells ++ windowCells importedLayout [0,1]
    apply List.mem_append_left
    exact Trace.Witness.register_mem r
  · intro k bound before prefixRun
    have index : k = 0 := by omega
    subst k
    change some CellRow.CSRWitness.before = some before at prefixRun
    obtain rfl := Option.some.inj prefixRun
    exact ⟨.inputRead 9,by kernel_rfl,by change (9 : RV.Reg) ≠ 0; decide⟩
  · intro address _
    simp [RV.read,CellRow.CSRWitness.before]
  · exact ⟨#v[0,1],by decide,by decide,rfl⟩

theorem satisfiable : ExecutionCompletenessSatisfiableClaim := by
  refine ⟨cells,CellRow.CSRWitness.before,1,CellRow.CSRWitness.first,admissible,?_,rfl,by decide,9,?_,rfl⟩
  · kernel_rfl
  · kernel_rfl

end Airbender.UnifiedReduced.Proth120.CompletenessWitness
