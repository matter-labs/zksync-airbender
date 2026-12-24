module
public import Human.Trace.UnifiedReduced.Proth120Inline
public import Proven.UnifiedReduced.Proth120.InlineTeardown
public import Proven.Trace.Construction.CellImages
import all Init.Data.List.Basic

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.InlineBoundaryConstruction
open Trace InitsTeardowns Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

private theorem tops_list (tops : Vector Nat 2) : tops.toList = [tops[0],tops[1]] := by
  have eta : tops = #v[tops[0],tops[1]] := by
    apply Vector.ext
    intro i bound
    interval_cases i <;> rfl
  exact congrArg Vector.toList eta

private theorem bounded_list (tops : Vector Nat 2) (bounded : ∀ s : Fin 2, tops[s] < 256) :
    ∀ top ∈ tops.toList, top < 256 := by
  intro top member
  rw [tops_list] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact bounded 0
  · obtain rfl := List.mem_singleton.mp member
    exact bounded 1

private theorem actual_assignment (trace : WrapTrace) (image : Image proth120Modulus) (tops : Vector Nat 2)
    (position : Nat) (inside : position < trace.rows.length) :
    (inlineWitness (Inline.fill trace (InlineTeardown.assignment image tops)) tops).assignment position =
      Inline.assignment trace.rows[position].assignment (InlineTeardown.assignment image tops position) := by
  dsimp only [inlineWitness,Inline.fill]
  rw [List.getElem?_mapIdx,List.getElem?_eq_getElem inside]
  rfl

private theorem actual_token (trace : WrapTrace) (image : Image proth120Modulus) (tops : Vector Nat 2)
    (s : Fin 2) (position : Nat) (inside : position < trace.rows.length) :
    teardownToken importedLayout importedLayout.sets[s.val] tops[s] position
      ((inlineWitness (Inline.fill trace (InlineTeardown.assignment image tops)) tops).assignment position) =
    teardownToken importedLayout importedLayout.sets[s.val] tops[s] position
      (InlineTeardown.assignment image tops position) := by
  rw [actual_assignment trace image tops position inside]
  fin_cases s <;> rfl

private theorem actual_teardown (trace : WrapTrace) (image : Image proth120Modulus) (tops : Vector Nat 2)
    (length : trace.rows.length = 2 ^ importedLayout.traceLog) :
    (inlineWitness (Inline.fill trace (InlineTeardown.assignment image tops)) tops).teardownTokens =
      (InlineTeardown.witness image tops).teardownTokens := by
  unfold Witness.teardownTokens
  change (tops.toList.zip importedLayout.sets.toList).flatMap (fun (top,set) =>
    (rows importedLayout).map (fun position => teardownToken importedLayout set top position
      ((inlineWitness (Inline.fill trace (InlineTeardown.assignment image tops)) tops).assignment position))) =
    (tops.toList.zip importedLayout.sets.toList).flatMap (fun (top,set) =>
      (rows importedLayout).map (fun position => teardownToken importedLayout set top position
        (InlineTeardown.assignment image tops position)))
  have sets : importedLayout.sets.toList = [importedLayout.sets[0],importedLayout.sets[1]] := rfl
  rw [tops_list,sets]
  simp only [List.zip_cons_cons,List.zip_nil_left,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have one (s : Fin 2) :
      (rows importedLayout).map (fun position => teardownToken importedLayout importedLayout.sets[s.val] tops[s] position
        ((inlineWitness (Inline.fill trace (InlineTeardown.assignment image tops)) tops).assignment position)) =
      (rows importedLayout).map (fun position => teardownToken importedLayout importedLayout.sets[s.val] tops[s] position
        (InlineTeardown.assignment image tops position)) := by
    apply List.map_congr_left
    intro position member
    have inside : position < 2 ^ importedLayout.traceLog := List.mem_range.mp member
    exact actual_token trace image tops s position (by rw [length]; exact inside)
  exact congrArg₂ List.append (one 0) (one 1)

private theorem initial_ram_token (initial : RV.State) (address : BitVec 32)
    (zero : RV.read initial.mem address 4 = 0) :
    token (TimedMemory.nativeImage (CellInitial.initialImage initial) : Image proth120Modulus) (.ram address) =
      (Cell.ram address).initialToken 0 := by
  have read : ((Cell.ram address).readRV initial).getD 0 = 0 := by
    change (if RV.readable address 4 then some (RV.read initial.mem address 4) else none).getD 0 = 0
    rw [zero]
    split <;> rfl
  have point : (TimedMemory.nativeImage (CellInitial.initialImage initial) : Image proth120Modulus) (.ram address) =
      ((0,0),0) := by
    change (Clock.encode (p := proth120Modulus) 0, ((Cell.ram address).readRV initial).getD 0) = ((0,0),0)
    rw [read]
    rfl
  unfold token
  rw [point]
  rfl

theorem boundary (trace : WrapTrace) (initial : RV.State) (cells : List Cell)
    (image : Image proth120Modulus) (tops : Vector Nat 2)
    (bounded : ∀ s : Fin 2, tops[s] < 256)
    (domain : cells = registerCells ++ windowCells importedLayout tops.toList)
    (zero : ∀ address, Cell.ram address ∈ cells → RV.read initial.mem address 4 = 0)
    (length : trace.rows.length = 2 ^ importedLayout.traceLog)
    (initialImage : trace.initialMemory = cells.map (token (TimedMemory.nativeImage (CellInitial.initialImage initial))))
    (terminalImage : trace.terminalMemory = cells.map (token image)) :
    InlineBoundary (Inline.fill trace (InlineTeardown.assignment image tops)) tops := by
  have registerLength (f : Cell → MemoryToken proth120Modulus) : (registerCells.map f).length = 32 := by
    simp only [List.length_map]
    rfl
  constructor
  · change trace.initialMemory.drop 32 = (inlineWitness _ tops).initTokens
    rw [initialImage,domain,List.map_append,←registerLength (token (TimedMemory.nativeImage (CellInitial.initialImage initial))),List.drop_left]
    change _ = initTokens importedLayout tops.toList
    rw [InlineBoot.init_image (bounded_list tops bounded)]
    apply List.map_congr_left
    intro cell member
    obtain ⟨top,present,member⟩ := List.mem_flatMap.mp member
    obtain ⟨position,inside,rfl⟩ := List.mem_map.mp member
    apply initial_ram_token
    apply zero
    rw [domain]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨top,present,List.mem_map.mpr ⟨position,inside,rfl⟩⟩)
  · change trace.terminalMemory.drop 32 = (inlineWitness _ tops).teardownTokens
    rw [terminalImage,domain,List.map_append,←registerLength (token image),List.drop_left,
      actual_teardown trace image tops length,InlineTeardown.teardown_image image tops bounded]

end Airbender.UnifiedReduced.Proth120.InlineBoundaryConstruction
