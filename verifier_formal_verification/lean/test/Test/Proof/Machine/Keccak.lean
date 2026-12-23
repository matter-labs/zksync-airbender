module
public import Test.Proof.Machine.KeccakB

@[expose] public section

/-! The Keccak known answers (`test/Test/Machine/Checks.lean`): both runs (`KeccakSpecial5Run`, `KeccakF1600Run`) on the
lanes at `base`, Keccak-f[1600] of them evaluated in the kernel (`KeccakA.lean`, `KeccakB.lean`). -/

namespace RV.Checks
open Spec Delegation

theorem keccak_of (ws : List Word) (d : Vector Lane 25) (h : keccakF (readLanes (wordsAtBase ws) base 25) = d) :
    (∃ s, calls (.replicate 649 .keccak) (callStart ws 0 base 0) = some s ∧
      readLanes s.mem base 25 = d ∧ s.getReg 10 = Expected.keccakX10) ∧
    (∃ s, calls f1600Calls (callStart ws 0 base 0) = some s ∧
      readLanes s.mem base 25 = d ∧ s.getReg 10 = Expected.keccakX10) := by
  obtain ⟨s, h1, -, h3, h4⟩ := keccak_special5_run .regular (callStart ws 0 base 0) base buffer_base_lanes rfl rfl
  obtain ⟨t, t1, -, t3, t4⟩ := keccak_f1600_run .regular (callStart ws 0 base 0) base buffer_base_lanes rfl rfl
  exact ⟨⟨s, h1, h4.trans h, h3⟩, ⟨t, t1, t4.trans h, t3⟩⟩

theorem keccak : Keccak := by
  intro c hc
  have e : Expected.keccak = [Expected.keccak[0]'(by decide), Expected.keccak[1]'(by decide)] := rfl
  rw [e] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact keccak_of _ _ keccak_lanes0
  · exact keccak_of _ _ keccak_lanes1

end RV.Checks
