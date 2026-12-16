module
public import Machine.Delegations
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! `RV.Delegation.BlakeRoundOneHotClaim`: on a one-hot round mask the circuit's masked round (`blakeRoundMasked`) is
the reference round. -/

namespace RV.Delegation
open Spec

/-- A one-hot mask selects exactly round `r`. -/
theorem roundMaskBit_oneHot {c : Word} {r : Nat} (hr : r < 10) (h : c >>> 19 = 1#32 <<< r) (k : Fin 10) :
    roundMaskBit c k = decide (k.val = r) := by
  have := congrArg (·.getLsbD k.val) h
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] at this
  simp only [roundMaskBit, this]
  have := k.isLt
  by_cases hk : k.val = r <;> simp [hk] <;> omega

/-- A sum with one nonzero term. -/
theorem sum_finRange_ite {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    ((List.finRange n).map fun k => if k = i then f k else 0).sum = f i := by
  rw [← Fin.sum_univ_def, Finset.sum_ite_eq']; simp

/-- `round` reads the message only through the schedule `s`. -/
theorem round_congr {m' m : Vector Word 16} {s : Fin 16 → Fin 16} (h : ∀ i, m'[i] = m[s i]) (v : Vector Word 16) :
    round m' id v = round m s v := by
  simp only [round, id, h]

theorem blake_round_one_hot : BlakeRoundOneHotClaim := by
  intro state message control mem r bound mask
  have hr : r < 10 := by split at bound <;> omega
  have bit := roundMaskBit_oneHot hr mask
  have first : roundMaskBit control 0 = decide (r = 0) := by rw [bit]; simp [eq_comm]
  have final : maskedRoundFinal control = decide (r + 1 = if control.getLsbD 16 then 7 else 10) := by
    simp only [maskedRoundFinal, bit]
    cases hb : control.getLsbD 16 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at bound ⊢ <;>
      interval_cases r <;> decide
  have hfin : (⟨r % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ⟨r, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
  have hmix : (fun message state => round (maskedRoundMessage control message) id state) =
      fun message state => round message (SIGMA ⟨r % 10, Nat.mod_lt _ (by decide)⟩) state := by
    funext m v
    refine round_congr (fun pos => ?_) v
    have := sum_finRange_ite (fun k : Fin 10 => (m[SIGMA k pos]).toNat) ⟨r, hr⟩
    simp only [Fin.ext_iff, Fin.getElem_fin] at this
    simp only [maskedRoundMessage, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, bit, decide_eq_true_eq, hfin]
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [blakeRoundMasked, first, final, hmix]

end RV.Delegation
