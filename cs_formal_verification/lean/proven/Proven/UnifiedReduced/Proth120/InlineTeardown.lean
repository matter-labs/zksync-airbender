module
public import Proven.UnifiedReduced.Proth120.InlineDomain
public import Proven.UnifiedReduced.Proth120.InlineTrace
public import Mathlib.Tactic.IntervalCases
import all Init.Data.List.Basic

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.InlineTeardown
open Trace InitsTeardowns Arithmetic Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def assignment (image : Image proth120Modulus) (tops : Vector Nat 2) (position column : Nat) : F :=
  match column with
  | 126 => ((Word.ofBitVec (image (InlineBoot.cell tops[0] position)).2).lo : Nat)
  | 127 => ((Word.ofBitVec (image (InlineBoot.cell tops[0] position)).2).hi : Nat)
  | 128 => (image (InlineBoot.cell tops[0] position)).1.1
  | 129 => (image (InlineBoot.cell tops[0] position)).1.2
  | 130 => ((Word.ofBitVec (image (InlineBoot.cell tops[1] position)).2).lo : Nat)
  | 131 => ((Word.ofBitVec (image (InlineBoot.cell tops[1] position)).2).hi : Nat)
  | 132 => (image (InlineBoot.cell tops[1] position)).1.1
  | 133 => (image (InlineBoot.cell tops[1] position)).1.2
  | _ => 0

def witness (image : Image proth120Modulus) (tops : Vector Nat 2) : Witness proth120Modulus importedLayout :=
  ⟨tops,assignment image tops⟩

theorem time_pair (image : Image proth120Modulus) (tops : Vector Nat 2) (position : Nat) (s : Fin 2) :
    rawPair (assignment image tops position) importedLayout.sets[s.val].timestamp =
      (image (InlineBoot.cell tops[s] position)).1 := by
  fin_cases s <;> rfl

theorem value_pair (word : BitVec 32) :
    Nat.pair ((Word.ofBitVec word).lo : F).val ((Word.ofBitVec word).hi : F).val =
      Nat.pair (Word.ofBitVec word).lo (Word.ofBitVec word).hi := by
  rw [ZMod.val_natCast_of_lt (lt_trans (Word.ofBitVec_bound word).1 (by decide : 65536 < proth120Modulus)),
      ZMod.val_natCast_of_lt (lt_trans (Word.ofBitVec_bound word).2 (by decide : 65536 < proth120Modulus))]

theorem value_fields (image : Image proth120Modulus) (tops : Vector Nat 2) (position : Nat) (s : Fin 2) :
    pairCode (assignment image tops position) importedLayout.sets[s.val].value =
      Nat.pair (Word.ofBitVec (image (InlineBoot.cell tops[s] position)).2).lo
        (Word.ofBitVec (image (InlineBoot.cell tops[s] position)).2).hi := by
  fin_cases s <;> exact value_pair _

theorem set_token (image : Image proth120Modulus) (tops : Vector Nat 2) (s : Fin 2)
    (position : Nat) (bounded : tops[s] < 256) (inside : position < 2 ^ importedLayout.traceLog) :
    teardownToken importedLayout importedLayout.sets[s.val] tops[s] position (assignment image tops position) =
      token image (InlineBoot.cell tops[s] position) := by
  let slot : Fin importedLayout.sets.size := ⟨s.val,s.isLt⟩
  have source := (window_tokens (witness image tops) slot ⟨position,inside⟩ bounded).2.2.2
  dsimp only [witness] at source
  change teardownToken importedLayout importedLayout.sets[s.val] tops[s] position (assignment image tops position) =
    (⟨(InlineBoot.cell tops[s] position).addressCode,
      rawPair (assignment image tops position) importedLayout.sets[s.val].timestamp,
      pairCode (assignment image tops position) importedLayout.sets[s.val].value⟩ : MemoryToken proth120Modulus) at source
  rw [time_pair,value_fields] at source
  exact source

theorem teardown_image (image : Image proth120Modulus) (tops : Vector Nat 2)
    (bounded : ∀ s : Fin 2, tops[s] < 256) :
    (witness image tops).teardownTokens = (windowCells importedLayout tops.toList).map (token image) := by
  have eta : tops = #v[tops[0],tops[1]] := by
    apply Vector.ext
    intro i bound
    interval_cases i <;> rfl
  have tops_list : tops.toList = [tops[0],tops[1]] := congrArg Vector.toList eta
  have sets_list : importedLayout.sets.toList = [importedLayout.sets[0],importedLayout.sets[1]] := rfl
  unfold Witness.teardownTokens windowCells witness
  rw [tops_list,sets_list]
  simp only [List.zip_cons_cons,List.zip_nil_left,List.flatMap_cons,List.flatMap_nil,
    List.map_append,List.map_map,List.append_nil,Function.comp_def]
  have one (s : Fin 2) :
      (rows importedLayout).map (fun position => teardownToken importedLayout importedLayout.sets[s.val] tops[s] position
        (assignment image tops position)) =
      (rows importedLayout).map (fun position => token image (InlineBoot.cell tops[s] position)) := by
    apply List.map_congr_left
    intro position member
    change position ∈ List.range (2 ^ importedLayout.traceLog) at member
    have inside : position < 2 ^ importedLayout.traceLog := by simpa only [List.mem_range] using member
    exact set_token image tops s position (bounded s) inside
  exact congrArg₂ List.append (one 0) (one 1)

end Airbender.UnifiedReduced.Proth120.InlineTeardown
