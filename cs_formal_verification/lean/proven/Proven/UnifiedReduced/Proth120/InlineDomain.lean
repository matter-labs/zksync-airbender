module
public import Human.Helpers.Context.RVPooledBoundary
public import Proven.Final.Circuits.UnifiedReduced.Proth120Windows
public import Proven.InitsTeardowns.Claims
public import Proven.Trace.RVRowWitness
public import Proven.Trace.Construction.Memory
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.InlineBoot
open Trace InitsTeardowns
set_option warningAsError true
set_option maxRecDepth 32768

abbrev cell (top position : Nat) : Cell :=
  .ram (BitVec.ofNat 32 (windowAddress importedLayout top position))

theorem address_bound {top position : Nat} (ht : top < 256) (hr : position < 2 ^ importedLayout.traceLog) :
    windowAddress importedLayout top position < 2 ^ 31 := by
  change top * 8388608 + position * 4 < 2147483648
  change position < 2097152 at hr
  omega

theorem aligned {top position : Nat} (ht : top < 256) (hr : position < 2 ^ importedLayout.traceLog) :
    (cell top position).Aligned := by
  let w : Witness proth120Modulus importedLayout := ⟨#v[top,0],fun _ _ => 0⟩
  exact (window_tokens w ⟨0,by decide⟩ ⟨position,hr⟩ ht).2.1

theorem init_token {top position : Nat} (ht : top < 256) (hr : position < 2 ^ importedLayout.traceLog) :
    initToken (p := proth120Modulus) importedLayout top position = (cell top position).initialToken 0 := by
  let w : Witness proth120Modulus importedLayout := ⟨#v[top,0],fun _ _ => 0⟩
  exact (window_tokens w ⟨0,by decide⟩ ⟨position,hr⟩ ht).2.2.1

theorem window_injective {a b r s : Nat} (ha : a < 256) (hb : b < 256)
    (hr : r < 2 ^ importedLayout.traceLog) (hs : s < 2 ^ importedLayout.traceLog)
    (same : cell a r = cell b s) : a = b ∧ r = s := by
  have eq := congrArg BitVec.toNat (Cell.ram.inj same)
  have leftBound : windowAddress importedLayout a r < 2 ^ 32 := lt_trans (address_bound ha hr) (by decide)
  have rightBound : windowAddress importedLayout b s < 2 ^ 32 := lt_trans (address_bound hb hs) (by decide)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leftBound,Nat.mod_eq_of_lt rightBound] at eq
  change a * 8388608 + r * 4 = b * 8388608 + s * 4 at eq
  change r < 2097152 at hr
  change s < 2097152 at hs
  omega

theorem windows_nodup {tops : List Nat} (increasing : tops.Pairwise (· < ·))
    (bounded : ∀ t ∈ tops, t < 256) : (windowCells importedLayout tops).Nodup := by
  unfold windowCells
  rw [List.nodup_flatMap]
  refine ⟨fun top present => ?_, ?_⟩
  · refine List.nodup_range.map_on fun r hr s hs same => ?_
    exact (window_injective (bounded _ present) (bounded _ present) (List.mem_range.mp hr)
      (List.mem_range.mp hs) same).2
  · refine increasing.imp_of_mem fun {a b} ha hb less => ?_
    intro c left right
    simp only [rows,List.mem_map,List.mem_range] at left right
    obtain ⟨r,hr,rfl⟩ := left
    obtain ⟨s,hs,same⟩ := right
    have eq := (window_injective (bounded _ hb) (bounded _ ha) hs hr same).1
    omega

theorem init_image {tops : List Nat} (bounded : ∀ t ∈ tops, t < 256) :
    initTokens (p := proth120Modulus) importedLayout tops = ROMView.nativeBootImage (windowCells importedLayout tops) := by
  unfold initTokens ROMView.nativeBootImage windowCells
  rw [List.map_flatMap]
  apply InitsTeardowns.Proofs.flatMap_congr_mem
  intro top present
  rw [List.map_map]
  apply List.map_congr_left
  intro position inside
  exact init_token (bounded _ present) (List.mem_range.mp inside)

theorem cells_nodup {tops : List Nat} (increasing : tops.Pairwise (· < ·))
    (bounded : ∀ t ∈ tops, t < 256) : (registerCells ++ windowCells importedLayout tops).Nodup := by
  rw [List.nodup_append]
  refine ⟨by decide +kernel,windows_nodup increasing bounded,?_⟩
  intro left registers right windows same
  obtain ⟨index,_,reg⟩ := List.mem_map.mp registers
  obtain ⟨top,_,member⟩ := List.mem_flatMap.mp windows
  obtain ⟨position,_,ram⟩ := List.mem_map.mp member
  rw [←reg,←ram] at same
  cases same

end Airbender.UnifiedReduced.Proth120.InlineBoot
