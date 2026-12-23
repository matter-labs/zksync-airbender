module
public import Test.Proof.Machine.KeccakA

@[expose] public section

/-! Keccak-f[1600] of the lanes of `Expected.keccak`'s runs: rounds 12 … 23 from the states of `KeccakA.lean`,
evaluated in the kernel. -/

namespace RV.Checks
open Spec

theorem keccakF_halves (A : Vector Lane 25) : keccakF A =
    keccakRounds ((List.finRange 24).drop 12) (keccakRounds ((List.finRange 24).take 12) A) := by
  rw [keccakF, ← List.take_append_drop 12 (List.finRange 24), List.foldl_append]; rfl

theorem keccak_lanes0 : keccakF (readLanes (wordsAtBase (Expected.keccak[0]'(by decide)).1) base 25) =
    (Expected.keccak[0]'(by decide)).2 := by
  rw [keccakF_halves, keccak_first0]
  decide +kernel

theorem keccak_lanes1 : keccakF (readLanes (wordsAtBase (Expected.keccak[1]'(by decide)).1) base 25) =
    (Expected.keccak[1]'(by decide)).2 := by
  rw [keccakF_halves, keccak_first1]
  decide +kernel

end RV.Checks
