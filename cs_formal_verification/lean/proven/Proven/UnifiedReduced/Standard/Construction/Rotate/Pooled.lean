module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.PooledModel
public import Proven.UnifiedReduced.Standard.Construction.Rotate.Tables
public import Proven.UnifiedReduced.Standard.Construction.Binary.Pooled

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem byte_nat (value : BitVec 32) (j : Fin 4) :
    (value.extractLsb' (8 * j.val) 8).toNat = value.toNat / 256^j.val % 256 := by
  simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem tuple_parts (kind : Fin 4) (args : Arguments) (i : Fin 4) :
    tuple kind (Binary.byte args.first i) (Binary.byte args.second i) =
      (#v[(Binary.byte args.first i).toNat, (Binary.byte args.second i).toNat,
        part kind args i 0, part kind args i 1, part kind args i 2, part kind args i 3,0,0,0,47 + kind.val] : Vector Nat 10) := by
  have bytes (j : Fin 4) : part kind args i j =
      (Airbender.Arithmetic.rotatedByte32 (args.first ^^^ args.second) kind i).toNat / 256^j.val % 256 :=
    byte_nat _ j
  simp only [tuple, ← contribution kind args i, bytes 0, bytes 1, bytes 2, bytes 3]
  norm_num

theorem target_member (profile : Profile) (rom : Nat → BitVec 32) (kind : Fin 4) (args : Arguments) (i : Fin 5) :
    (Bytes.tableFor profile rom).Contains #[] (target profile kind args i) := by
  by_cases zero : i.val = 0
  · have same : target profile kind args i = Binary.target profile .xor args 0 := by
      simp [target, zero, Binary.target]
    rw [same]
    exact Binary.target_member profile rom .xor args 0
  · let j : Fin 4 := ⟨i.val - 1, by have bound := i.isLt; omega⟩
    obtain ⟨index, equality⟩ := fixed_row kind (Binary.byte args.first j) (Binary.byte args.second j)
    have exactTuple := (tuple_parts kind args j).symm.trans equality
    have same : target profile kind args i =
        (Setup.fixedRow index).map (fun n : Nat => (n : ZMod profile.modulus)) := by
      simpa [target, zero, j] using congrArg (Vector.map (fun n : Nat => (n : ZMod profile.modulus))) exactTuple
    rw [same]
    exact Bytes.fixed_member profile rom index

theorem pooled (profile : Profile) (rom : Nat → BitVec 32) (kind : Fin 4) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).Contains
      (Verification.environment (assignment profile kind s args)) := by
  have same := query profile rom kind s args i
  have member := target_member profile rom kind args i
  rw [← Vector.toList_map] at same
  unfold Lookup.Contains
  cases profile <;> fin_cases i
  all_goals have vectorEq := Vector.toList_inj.mp same
  all_goals rw [vectorEq]
  all_goals exact member

end Airbender.UnifiedReduced.Standard.Construction.Rotate
