module
import all Mathlib.Data.List.Sort
public import Proven.Trace.Construction.UnifiedTeardown
public import Proven.NonVacuous.MachineBoot
public import Proven.Trace.RVRowWitness

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedBoundary
open InitsTeardowns Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- All verifier-admitted unified RAM windows, paired in actual native instances. -/
def instances (image : Image babyBearModulus) : List (Witness babyBearModulus unifiedLayout) :=
  (List.range 32).map fun i => witness image #v[2*i,2*i+1]

theorem top_bits (image : Image babyBearModulus) :
    (instances image).flatMap (fun w => w.topBits.toList) = List.range maxTopBit := by
  kernel_rfl

theorem checked (image : Image babyBearModulus) :
    TopBitsChecked ((instances image).flatMap (fun w => w.topBits.toList)) := by
  rw [top_bits]
  exact (InitsTeardowns.Proofs.claims (layout := unifiedLayout) ⟨rfl,Or.inl rfl⟩).checkable

def cells : List Cell := registerCells ++ windowCells unifiedLayout (List.range maxTopBit)

theorem domain (image : Image babyBearModulus) :
    cells = registerCells ++ windowCells unifiedLayout ((instances image).flatMap fun w => w.topBits.toList) := by
  rw [top_bits]
  rfl

theorem cells_aligned : ∀ cell ∈ cells, cell.Aligned := by
  let image : Image babyBearModulus := fun _ => ((0,0),0)
  rw [domain image]
  exact NonVacuous.Machine.cells_aligned unifiedLayout (InitsTeardowns.Proofs.claims ⟨rfl,Or.inl rfl⟩)
    (instances image) (checked image)

theorem cells_distinct : cells.Nodup := by
  let image : Image babyBearModulus := fun _ => ((0,0),0)
  rw [domain image]
  exact NonVacuous.Machine.cells_distinct unifiedLayout (InitsTeardowns.Proofs.claims ⟨rfl,Or.inl rfl⟩)
    (instances image) (checked image)

theorem register_mem (reg : RV.Reg) : Cell.register reg ∈ cells := by
  apply List.mem_append_left
  exact Trace.Witness.register_mem reg

theorem ram_mem (address : BitVec 32) (aligned : (Cell.ram address).Aligned)
    (below : address.toNat < 2147483648) : Cell.ram address ∈ cells := by
  apply List.mem_append_right
  exact InitsTeardowns.Proofs.covered ⟨rfl,Or.inl rfl⟩ address aligned below

/-- All terminal native windows are populated from the computed final image. -/
theorem terminal_image (image : Image babyBearModulus) :
    (instances image).flatMap Witness.teardownTokens =
      (windowCells unifiedLayout (List.range maxTopBit)).map (token image) := by
  have one : ∀ w ∈ instances image, w.teardownTokens =
      (windowCells unifiedLayout w.topBits.toList).map (token image) := by
    intro w member
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp inside
    apply teardown_image
    intro s
    fin_cases s
    · change 2*i < 64; omega
    · change 2*i+1 < 64; omega
  calc
    (instances image).flatMap Witness.teardownTokens =
        (instances image).flatMap (fun w => (windowCells unifiedLayout w.topBits.toList).map (token image)) :=
      InitsTeardowns.Proofs.flatMap_congr_mem one
    _ = (windowCells unifiedLayout ((instances image).flatMap fun w => w.topBits.toList)).map (token image) := by
      simp only [windowCells,List.map_flatMap,List.flatMap_assoc]
    _ = _ := by rw [top_bits]

end Airbender.Trace.Construction.UnifiedBoundary
