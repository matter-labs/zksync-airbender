module
public import Test.Machine.Checks
public import Proof.Deleg

@[expose] public section

/-! The known answers of the delegations (`test/Test/Machine/Checks.lean`): each run is one of
`spec/Machine/DelegationRuns.lean`'s
(its layout meets the run's conditions), and what it computes is evaluated in the kernel. bigint has no runs: one
call, evaluated. -/

namespace RV.Checks
open Spec Delegation

theorem buffer_base : Buffer base 96 128 := by unfold Buffer; decide
theorem buffer_base64 : Buffer base 64 64 := by unfold Buffer; decide
theorem buffer_base128 : Buffer (base + 128) 64 64 := by unfold Buffer; decide
theorem buffer_base_lanes : Buffer base 248 256 := by unfold Buffer; decide

theorem blake_round_of (w : Vector Word 5) (d : Vector Word 8)
    (e12 : (readWords (wordsAtBase (blakeLayout w)) (base + 32) 16)[12] = 20 ^^^ IV 4)
    (e14 : (readWords (wordsAtBase (blakeLayout w)) (base + 32) 16)[14] = 0xFFFFFFFF ^^^ IV 6)
    (h : compress (readWords (wordsAtBase (blakeLayout w)) base 8)
      (readWords (wordsAtBase (blakeLayout w)) (base + 128) 16) 20 true = d) :
    ∃ s, calls (.replicate 7 .blakeRound) (callStart (blakeLayout w) base (base + 128) 0x90000) = some s ∧
      readWords s.mem base 8 = d := by
  obtain ⟨s, h1, -, h3⟩ := blake_compress_run .regular (callStart (blakeLayout w) base (base + 128) 0x90000) base
    (base + 128) 20 true buffer_base buffer_base128 (by unfold Apart; decide) rfl rfl rfl e12 e14
  exact ⟨s, h1, h3.trans h⟩

theorem blake_round : BlakeRound := by
  intro c hc
  simp only [Expected.blakeRound, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;>
    exact blake_round_of _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem blake_hash_of (ws : List Word) (d : Vector Word 8)
    (h : hash2 (readWords (wordsAtBase ws) base 8) (readWords (wordsAtBase ws) (base + 128) 8) = d) :
    ∃ s, calls (.replicate 7 .blakeRound) (callStart ws base (base + 128) 0xd0000) = some s ∧
      readWords s.mem base 8 = d := by
  obtain ⟨s, h1, -, h3⟩ := blake_hash_run .regular (callStart ws base (base + 128) 0xd0000) base (base + 128) false
    buffer_base buffer_base128 (by unfold Apart; decide) rfl rfl rfl
  exact ⟨s, h1, h3.trans h⟩

theorem blake_hash : BlakeHash := by
  intro c hc
  simp only [Expected.blakeHash, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact blake_hash_of _ _ (by decide +kernel)

theorem blake_g_of (ws : List Word) (d : Vector Word 16)
    (h : (List.finRange 7).foldl (fun v r => round (readWords (wordsAtBase ws) (base + 64) 16)
      (SIGMA (r.castLE (by decide))) v) (readWords (wordsAtBase ws) base 16) = d) :
    ∃ s, calls (.replicate 56 .blakeG) (callStart ws base (base + 64) 0x80) = some s ∧
      readWords s.mem base 16 = d ∧ s.getReg 12 = 0x80 := by
  obtain ⟨s, h1, -, h3, h4⟩ := blake_g_run .regular (callStart ws base (base + 64) 0x80) base (base + 64)
    buffer_base64 (by unfold Buffer; decide) (by decide) rfl rfl rfl
  exact ⟨s, h1, h4.trans h, h3⟩

theorem blake_g : BlakeG := by
  intro c hc
  simp only [Expected.blakeG, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact blake_g_of _ _ (by decide +kernel)

theorem bigint : Bigint := by
  unfold Bigint
  decide +kernel

end RV.Checks
