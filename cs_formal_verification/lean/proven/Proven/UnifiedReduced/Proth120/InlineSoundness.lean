module
public import Human.Trace.UnifiedReduced.Proth120Inline
public import Proven.UnifiedReduced.Proth120.InlineDomain
public import Proven.Trace.ListTransport
public import Proven.Trace.RVBootSeed

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.InlineSoundness
open Trace InitsTeardowns
set_option warningAsError true
set_option maxRecDepth 32768

private theorem reads_zero (initial : RV.State) (cells : List Cell)
    (relation : List.Forall₂ (fun cell token => ∃ value, cell.readRV initial = some value ∧
      token = cell.initialToken (p := proth120Modulus) value) cells (ROMView.nativeBootImage cells)) :
    ∀ cell ∈ cells, cell.readRV initial = some 0 := by
  induction cells with
  | nil => simp
  | cons cell rest ih =>
    obtain ⟨⟨value,read,same⟩,tail⟩ := List.forall₂_cons.mp relation
    intro other member
    rcases List.mem_cons.mp member with rfl | member
    · rw [read,Trace.Proofs.initialToken_injective same.symm]
    · exact ih tail other member

private theorem tops_list (tops : Vector Nat 2) : tops.toList = [tops[0],tops[1]] := by
  have eta : tops = #v[tops[0],tops[1]] := by
    apply Vector.ext
    intro i inside
    interval_cases i <;> rfl
  exact congrArg Vector.toList eta

theorem ram_zero {trace initial cells} (tops : Vector Nat 2) (inputs : PaddedInputs trace initial cells)
    (bounded : ∀ s : Fin 2, tops[s] < 256)
    (domain : cells = registerCells ++ windowCells importedLayout tops.toList) (boundary : InlineBoundary trace tops) :
    ∀ address, Cell.ram address ∈ cells → RV.read initial.mem address 4 = 0 := by
  have image := Trace.Proofs.rvImage_reads cells trace.initialMemory inputs.image
  have dropped := ListTransport.drop image 32
  have cellDrop : cells.drop 32 = windowCells importedLayout tops.toList := by
    rw [domain,show (32 : Nat) = registerCells.length by rfl,List.drop_left]
  have boundedList : ∀ top ∈ tops.toList, top < 256 := by
    intro top member
    rw [tops_list] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact bounded 0
    · obtain rfl := List.mem_singleton.mp member
      exact bounded 1
  have boot : (inlineWitness trace tops).initTokens = ROMView.nativeBootImage (windowCells importedLayout tops.toList) :=
    InlineBoot.init_image boundedList
  rw [cellDrop,boundary.1,boot] at dropped
  have zero := reads_zero initial _ dropped
  intro address member
  rw [domain] at member
  rcases List.mem_append.mp member with registers | windows
  · unfold registerCells at registers
    obtain ⟨index,_,impossible⟩ := List.mem_map.mp registers
    cases impossible
  · have read := zero _ windows
    change (if RV.readable address 4 then some (RV.read initial.mem address 4) else none) = some 0 at read
    split at read
    · exact Option.some.inj read
    · cases read

end Airbender.UnifiedReduced.Proth120.InlineSoundness
