module
import all Mathlib.Data.List.Sort
public import Proven.InitsTeardowns.Claims
public import Proven.Trace.Construction.Memory
public import Proven.KernelRfl
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedBoundary
open InitsTeardowns Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The actual inline memory set's cell, independent of its terminal contents. -/
def windowCell (top row : Nat) : Cell :=
  .ram (BitVec.ofNat 32 (windowAddress unifiedLayout top row))

/-- Populate exactly the imported terminal columns from the computed final image. -/
def assignment (image : Image babyBearModulus) (tops : Vector Nat 2) (row column : Nat) : ZMod babyBearModulus :=
  match column with
  | 126 => ((Word.ofBitVec (image (windowCell tops[0] row)).2).lo : Nat)
  | 127 => ((Word.ofBitVec (image (windowCell tops[0] row)).2).hi : Nat)
  | 128 => (image (windowCell tops[0] row)).1.1
  | 129 => (image (windowCell tops[0] row)).1.2
  | 130 => ((Word.ofBitVec (image (windowCell tops[1] row)).2).lo : Nat)
  | 131 => ((Word.ofBitVec (image (windowCell tops[1] row)).2).hi : Nat)
  | 132 => (image (windowCell tops[1] row)).1.1
  | 133 => (image (windowCell tops[1] row)).1.2
  | _ => 0

def witness (image : Image babyBearModulus) (tops : Vector Nat 2) : Witness babyBearModulus unifiedLayout where
  topBits := tops
  assignment := assignment image tops

theorem low_val (word : BitVec 32) : ((Word.ofBitVec word).lo : ZMod babyBearModulus).val = (Word.ofBitVec word).lo :=
  InitsTeardowns.Proofs.natCast_val (lt_trans (Word.ofBitVec_bound word).1 (by decide))

theorem high_val (word : BitVec 32) : ((Word.ofBitVec word).hi : ZMod babyBearModulus).val = (Word.ofBitVec word).hi :=
  InitsTeardowns.Proofs.natCast_val (lt_trans (Word.ofBitVec_bound word).2 (by decide))

theorem time_pair (image : Image babyBearModulus) (tops : Vector Nat 2) (row : Nat) (s : Fin 2) :
    rawPair (assignment image tops row) unifiedLayout.sets[s].timestamp =
      (image (windowCell tops[s] row)).1 := by
  fin_cases s <;> rfl

theorem value_pair (word : BitVec 32) :
    Nat.pair ((Word.ofBitVec word).lo : ZMod babyBearModulus).val
      ((Word.ofBitVec word).hi : ZMod babyBearModulus).val =
    Nat.pair (Word.ofBitVec word).lo (Word.ofBitVec word).hi := by
  rw [low_val,high_val]

theorem value_fields (image : Image babyBearModulus) (tops : Vector Nat 2) (row : Nat) (s : Fin 2) :
    pairCode (assignment image tops row) unifiedLayout.sets[s].value =
      Nat.pair (Word.ofBitVec (image (windowCell tops[s] row)).2).lo
        (Word.ofBitVec (image (windowCell tops[s] row)).2).hi := by
  fin_cases s <;> exact value_pair _

/-- Each imported teardown tuple equals the final token at its actual RAM cell. -/
theorem set_token (image : Image babyBearModulus) (tops : Vector Nat 2) (s : Fin 2)
    (row : Nat) (bounded : tops[s] < maxTopBit) (inside : row < 2 ^ unifiedLayout.traceLog) :
    teardownToken unifiedLayout unifiedLayout.sets[s] tops[s] row (assignment image tops row) =
      token image (windowCell tops[s] row) := by
  have address := InitsTeardowns.Proofs.addressCode_eq (layout := unifiedLayout) ⟨rfl,Or.inl rfl⟩ bounded inside
  unfold teardownToken
  rw [address,time_pair,value_fields]
  rfl

/-- A complete inline instance carries the final token of every cell in its two windows. -/
theorem teardown_image (image : Image babyBearModulus) (tops : Vector Nat 2)
    (bounded : ∀ s : Fin 2, tops[s] < maxTopBit) :
    (witness image tops).teardownTokens = (windowCells unifiedLayout tops.toList).map (token image) := by
  have eta : tops = #v[tops[0],tops[1]] := by
    apply Vector.ext
    intro i bound
    interval_cases i <;> rfl
  have tops_list : tops.toList = [tops[0],tops[1]] := congrArg Vector.toList eta
  have sets_list : unifiedLayout.sets.toList = [unifiedLayout.sets[0],unifiedLayout.sets[1]] := rfl
  unfold Witness.teardownTokens windowCells witness
  rw [tops_list,sets_list]
  simp only [List.zip_cons_cons,List.zip_nil_left,List.flatMap_cons,List.flatMap_nil,
    List.map_append,List.map_map,List.append_nil]
  have one (s : Fin 2) :
      (rows unifiedLayout).map (fun row => teardownToken unifiedLayout unifiedLayout.sets[s] tops[s] row
        (assignment image tops row)) =
      (rows unifiedLayout).map (fun row => token image (windowCell tops[s] row)) := by
    apply List.map_congr_left
    intro row member
    exact set_token image tops s row (bounded s) (List.mem_range.mp member)
  exact congrArg₂ List.append (one 0) (one 1)

end Airbender.Trace.Construction.UnifiedBoundary
