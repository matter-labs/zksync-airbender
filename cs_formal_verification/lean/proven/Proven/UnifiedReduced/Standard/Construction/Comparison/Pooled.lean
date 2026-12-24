module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.PooledModel
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem target_member (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode)
    (s : Modular.FrameConstruction.Parameters) (args : Arguments) (i : Fin 5) :
    (Bytes.tableFor profile rom).Contains #[] (target profile mode s args i) := by
  fin_cases i
  · let k : Fin 131072 := ⟨difference mode args % 65536 + difference mode args / 65536, by
      have h := difference_bound mode args
      have lo := Nat.mod_lt (difference mode args) (by decide : 0 < 65536)
      omega⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 524545, by have h := k.isLt; omega⟩
    rw [zero_row k] at member
    simpa [target, zeroRow, k, zeroBit] using member
  · let k : Fin 65536 := ⟨args.first.toNat / 65536, by have h := args.first.isLt; omega⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 655617, by have h := k.isLt; omega⟩
    rw [sign_row k] at member
    simpa [target, signRow, k, signFirst] using member
  · let k : Fin 65536 := ⟨(right mode args).toNat / 65536, by have h := (right mode args).isLt; omega⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 655617, by have h := k.isLt; omega⟩
    rw [sign_row k] at member
    simpa [target, signRow, k, signRight] using member
  · let k : Fin 128 := ⟨key mode args, key_bound mode args⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 786689, by have h := k.isLt; omega⟩
    rw [conditional_row k] at member
    simpa [target, conditionalRow, k, result] using member
  · let k : Fin 65536 := ⟨(s.pc + 4) % 65536, Nat.mod_lt _ (by decide)⟩
    have member := Bytes.fixed_member profile rom ⟨k.val + 721153, by have h := k.isLt; omega⟩
    rw [cleanup_row k] at member
    simpa [target, cleanupRow, k, cleanLow] using member

theorem pooled (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode)
    (s : Modular.FrameConstruction.Parameters) (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).Contains
      (Verification.environment (assignment profile mode s args)) := by
  have same := query profile rom mode s args i
  have member := target_member profile rom mode s args i
  rw [← Vector.toList_map] at same
  unfold Lookup.Contains
  cases profile <;> fin_cases i
  all_goals have vectorEq := Vector.toList_inj.mp same
  all_goals rw [vectorEq]
  all_goals exact member

end Airbender.UnifiedReduced.Standard.Construction.Comparison
