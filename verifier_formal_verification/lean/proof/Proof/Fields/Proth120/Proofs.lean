module
public import Fields.Proth120
public import Mathlib.NumberTheory.LucasPrimality

@[expose] public section

/-! # Proth120: `q` is prime (kernel-checked, not meant to be read)

The claim `QPrime`. Lucas: `q - 1 = 7·2^120`, generator 3. -/

namespace Fields.Proth120

theorem q_prime : q.Prime := by
  refine lucas_primality q 3 (by decide +kernel) fun r hr hd => ?_
  have h : r ∣ 7 * 2 ^ 120 := hd
  have : r = 7 ∨ r = 2 := by
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  rcases this with rfl | rfl <;> decide +kernel

/-- A statement about every proof of `QPrime` holds if it holds for `q_prime` (proofs of a `Prop` are equal): the
known answers stated `∀ qPrime : QPrime, …` are evaluated at `q_prime`. -/
theorem forall_qPrime {P : QPrime → Prop} (h : P q_prime) (i : QPrime) : P i := h

end Fields.Proth120
