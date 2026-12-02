module
public import Proven.UnifiedReduced.Standard.Construction.Control.PooledModel
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem target_member (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode)
    (s : Modular.FrameConstruction.Parameters) (args : Arguments) (pcFits : s.pc + 4 < 4294967296) (i : Fin 5) :
    (Bytes.tableFor profile rom).Contains #[] (pooledTarget profile mode s args i) := by
  fin_cases i
  · let k : Fin 131072 := ⟨difference mode s args % 65536 + difference mode s args / 65536, by
      have h := difference_bound mode s args
      have lo := Nat.mod_lt (difference mode s args) (by decide : 0 < 65536)
      omega⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 524545, by have h := k.isLt; omega⟩
    rw [Comparison.zero_row k] at member
    simpa [pooledTarget, Comparison.zeroRow, k, zeroBit] using member
  · let k : Fin 65536 := ⟨readFirst mode args / 65536, by have h := first_bound mode args; omega⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 655617, by have h := k.isLt; omega⟩
    rw [Comparison.sign_row k] at member
    simpa [pooledTarget, Comparison.signRow, k] using member
  · let k : Fin 65536 := ⟨readSecond mode args / 65536, by have h := second_bound mode args; omega⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 655617, by have h := k.isLt; omega⟩
    rw [Comparison.sign_row k] at member
    simpa [pooledTarget, Comparison.signRow, k] using member
  · let k : Fin 128 := ⟨key mode s args, key_bound mode s args pcFits⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 786689, by have h := k.isLt; omega⟩
    rw [Comparison.conditional_row k] at member
    simpa [pooledTarget, Comparison.conditionalRow, k, resolved] using member
  · let k : Fin 65536 := ⟨target mode s args % 65536, Nat.mod_lt _ (by decide)⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 721153, by have h := k.isLt; omega⟩
    rw [Comparison.cleanup_row k] at member
    simpa [pooledTarget, Comparison.cleanupRow, k] using member

theorem pooled (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (zero : Bool)
    (s : Modular.FrameConstruction.Parameters) (args : Arguments) (pcFits : s.pc + 4 < 4294967296) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).Contains
      (Verification.environment (assignment profile mode zero s args)) := by
  have same := query profile rom mode zero s args i
  have member := target_member profile rom mode s args pcFits i
  rw [← Vector.toList_map] at same
  unfold Lookup.Contains
  cases profile <;> fin_cases i
  all_goals have vectorEq := Vector.toList_inj.mp same
  all_goals rw [vectorEq]
  all_goals exact member

end Airbender.UnifiedReduced.Standard.Construction.Control
