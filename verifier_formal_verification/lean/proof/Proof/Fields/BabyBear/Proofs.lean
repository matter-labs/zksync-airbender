module
public import Fields.BabyBear
public import Mathlib.Algebra.Group.Defs
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # BabyBear: the proofs that `E4` is a field (kernel-checked, not meant to be read)

The claims `E4.FieldLaws` (the laws `spec/Fields/BabyBear.lean` assembles into `Field E4`) and `PPrime`. `p` is prime
(Lucas: `p - 1 = 2^27·3·5`, generator 31); 11 and -11 are not squares mod `p` (Euler's criterion), so `a² - 11b² = 0`
only for `a = b = 0`, and the norm `n0² - 11n1²` of a nonzero `x` (`spec/Fields/BabyBear/Defs.lean`, `Inv`) is
nonzero. -/

namespace Fields.BabyBear

namespace E4

theorem mk_add_mk (a0 a1 a2 a3 b0 b1 b2 b3 : F) :
    (⟨a0, a1, a2, a3⟩ + ⟨b0, b1, b2, b3⟩ : E4) = ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3⟩ := rfl
theorem neg_mk (a0 a1 a2 a3 : F) : (-⟨a0, a1, a2, a3⟩ : E4) = ⟨-a0, -a1, -a2, -a3⟩ := rfl
theorem mk_sub_mk (a0 a1 a2 a3 b0 b1 b2 b3 : F) :
    (⟨a0, a1, a2, a3⟩ - ⟨b0, b1, b2, b3⟩ : E4) = ⟨a0 - b0, a1 - b1, a2 - b2, a3 - b3⟩ := rfl
theorem mk_mul_mk (a0 a1 a2 a3 b0 b1 b2 b3 : F) : (⟨a0, a1, a2, a3⟩ * ⟨b0, b1, b2, b3⟩ : E4) = ⟨
    a0 * b0 + 11 * a1 * b1 + 11 * a2 * b3 + 11 * a3 * b2, a0 * b1 + a1 * b0 + a2 * b2 + 11 * a3 * b3,
    a0 * b2 + 11 * a1 * b3 + a2 * b0 + 11 * a3 * b1, a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0⟩ := rfl
theorem zero_def : (0 : E4) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : E4) = ⟨1, 0, 0, 0⟩ := rfl
theorem natCast_def (n : ℕ) : (n : E4) = ⟨n, 0, 0, 0⟩ := rfl
theorem intCast_def (n : ℤ) : (n : E4) = ⟨n, 0, 0, 0⟩ := rfl
theorem inv_mk (c0 c1 c2 c3 : F) : (⟨c0, c1, c2, c3⟩ : E4)⁻¹ =
    let n0 := c0 ^ 2 + 11 * c1 ^ 2 - 22 * c2 * c3
    let n1 := 2 * c0 * c1 - c2 ^ 2 - 11 * c3 ^ 2
    let d := (n0 ^ 2 - 11 * n1 ^ 2)⁻¹
    ⟨c0 * (n0 * d) + 11 * c1 * (-n1 * d), c0 * (-n1 * d) + c1 * (n0 * d), -(c2 * (n0 * d) + 11 * c3 * (-n1 * d)),
      -(c2 * (-n1 * d) + c3 * (n0 * d))⟩ := rfl

theorem add_assoc (a b c : E4) : a + b + c = a + (b + c) := by
  obtain ⟨a0, a1, a2, a3⟩ := a; obtain ⟨b0, b1, b2, b3⟩ := b; obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [mk_add_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem add_comm (a b : E4) : a + b = b + a := by
  obtain ⟨a0, a1, a2, a3⟩ := a; obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [mk_add_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem zero_add (a : E4) : 0 + a = a := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  simp only [zero_def, mk_add_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem add_zero (a : E4) : a + 0 = a := by rw [add_comm, zero_add]
theorem neg_add_cancel (a : E4) : -a + a = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  simp only [zero_def, neg_mk, mk_add_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem sub_eq_add_neg (a b : E4) : a - b = a + -b := by
  obtain ⟨a0, a1, a2, a3⟩ := a; obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [neg_mk, mk_add_mk, mk_sub_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem mul_assoc (a b c : E4) : a * b * c = a * (b * c) := by
  obtain ⟨a0, a1, a2, a3⟩ := a; obtain ⟨b0, b1, b2, b3⟩ := b; obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [mk_mul_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem mul_comm (a b : E4) : a * b = b * a := by
  obtain ⟨a0, a1, a2, a3⟩ := a; obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [mk_mul_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem one_mul (a : E4) : 1 * a = a := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  simp only [one_def, mk_mul_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem mul_one (a : E4) : a * 1 = a := by rw [mul_comm, one_mul]
theorem zero_mul (a : E4) : 0 * a = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  simp only [zero_def, mk_mul_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem mul_zero (a : E4) : a * 0 = 0 := by rw [mul_comm, zero_mul]
theorem left_distrib (a b c : E4) : a * (b + c) = a * b + a * c := by
  obtain ⟨a0, a1, a2, a3⟩ := a; obtain ⟨b0, b1, b2, b3⟩ := b; obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [mk_add_mk, mk_mul_mk, mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
theorem right_distrib (a b c : E4) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c, mul_comm c]

theorem natCast_zero : ((0 : ℕ) : E4) = 0 := by simp only [natCast_def, Nat.cast_zero, zero_def]
theorem natCast_succ (n : ℕ) : ((n + 1 : ℕ) : E4) = n + 1 := by
  simp only [natCast_def, one_def, mk_add_mk, Nat.cast_succ, _root_.add_zero]
theorem natCast_mul_zero (a : E4) : ((0 : ℕ) : E4) * a = 0 := by rw [natCast_zero, zero_mul]
theorem natCast_succ_mul (n : ℕ) (a : E4) : ((n + 1 : ℕ) : E4) * a = n * a + a := by
  rw [natCast_succ, right_distrib, one_mul]

/-- `npow` by squaring (`npowBinRec`) is repeated multiplication. -/
theorem npowBinRec_succ (n : ℕ) (a : E4) : npowBinRec (n + 1) a = npowBinRec n a * a :=
  letI : Semigroup E4 := ⟨mul_assoc⟩
  _root_.npowBinRec_succ n a

theorem intCast_ofNat (n : ℕ) : ((n : ℤ) : E4) = n := by
  simp only [intCast_def, Int.cast_natCast, natCast_def]
theorem intCast_negSucc (n : ℕ) : (Int.negSucc n : E4) = -((n + 1 : ℕ) : E4) := by
  simp only [intCast_def, Int.cast_negSucc, natCast_def, neg_mk, neg_zero]
theorem intCast_mul_zero (a : E4) : ((0 : ℤ) : E4) * a = 0 := by
  rw [← Int.natCast_zero, intCast_ofNat, natCast_mul_zero]
theorem intCast_succ_mul (n : ℕ) (a : E4) : ((n.succ : ℤ) : E4) * a = (n : ℤ) * a + a := by
  rw [intCast_ofNat, intCast_ofNat, natCast_succ_mul]
theorem intCast_negSucc_mul (n : ℕ) (a : E4) : (Int.negSucc n : E4) * a = -((n.succ : ℤ) * a) := by
  rw [intCast_negSucc, intCast_ofNat]
  obtain ⟨a0, a1, a2, a3⟩ := a
  simp only [natCast_def, neg_mk, mk_mul_mk, mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end E4

/-! The inverse, using that `F` is a field (`Fact p.Prime`, an instance local to this section). -/
section Inverse

theorem p_prime : p.Prime := by
  refine lucas_primality p 31 (by decide +kernel) fun r hr hd => ?_
  have h : r ∣ 2 ^ 27 * 3 * 5 := hd
  have : r = 2 ∨ r = 3 ∨ r = 5 := by
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp h))
  rcases this with rfl | rfl | rfl <;> decide +kernel


local instance : Fact p.Prime := ⟨p_prime⟩

/-- Over a field, `u² = c·v²` with `c` not a square forces `u = v = 0`. -/
theorem eq_zero_of_sq_eq {c u v : F} (hc : ¬IsSquare c) (h : u ^ 2 = c * v ^ 2) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv
    exact hc ⟨u / v, by field_simp; linear_combination -h⟩
  subst hv
  simpa using h

theorem not_isSquare_11 : ¬IsSquare (11 : F) := fun h => by
  have := (ZMod.euler_criterion p (by decide)).mp h
  revert this
  decide +kernel

theorem not_isSquare_neg_11 : ¬IsSquare (-11 : F) := fun h => by
  have := (ZMod.euler_criterion p (by decide)).mp h
  revert this
  decide +kernel

namespace E4

/-- The norm `n0² - 11n1²` in `Inv` is nonzero for `x ≠ 0`. -/
theorem norm_ne_zero {c0 c1 c2 c3 : F} (h : (⟨c0, c1, c2, c3⟩ : E4) ≠ 0) :
    (c0 ^ 2 + 11 * c1 ^ 2 - 22 * c2 * c3) ^ 2 - 11 * (2 * c0 * c1 - c2 ^ 2 - 11 * c3 ^ 2) ^ 2 ≠ 0 := by
  intro hd
  -- `N = n0 + n1α = 0`
  obtain ⟨h0, h1⟩ := eq_zero_of_sq_eq not_isSquare_11 (u := c0 ^ 2 + 11 * c1 ^ 2 - 22 * c2 * c3)
    (v := 2 * c0 * c1 - c2 ^ 2 - 11 * c3 ^ 2) (by linear_combination hd)
  -- so `A² = αB²`; taking norms, `(c0² - 11c1²)² = -11·(c2² - 11c3²)²`
  obtain ⟨hA, hB⟩ := eq_zero_of_sq_eq not_isSquare_neg_11 (u := c0 ^ 2 - 11 * c1 ^ 2) (v := c2 ^ 2 - 11 * c3 ^ 2)
    (by linear_combination (c0 ^ 2 + 11 * c1 ^ 2 + 22 * c2 * c3) * h0 -
      11 * (2 * c0 * c1 + c2 ^ 2 + 11 * c3 ^ 2) * h1)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_eq not_isSquare_11 (u := c0) (v := c1) (by linear_combination hA)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_eq not_isSquare_11 (u := c2) (v := c3) (by linear_combination hB)
  exact h rfl

theorem mul_inv_cancel (a : E4) (h : a ≠ 0) : a * a⁻¹ = 1 := by
  obtain ⟨c0, c1, c2, c3⟩ := a
  have hd := mul_inv_cancel₀ (norm_ne_zero h)
  simp only [inv_mk, one_def, mk_mul_mk, mk.injEq]
  exact ⟨by linear_combination hd, by ring, by ring, by ring⟩

theorem inv_zero : (0 : E4)⁻¹ = 0 := by decide +kernel
theorem zero_ne_one : (0 : E4) ≠ 1 := by decide

end E4
end Inverse

namespace E4

theorem field_laws : FieldLaws where
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := left_distrib
  right_distrib := right_distrib
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_inv_cancel := mul_inv_cancel
  inv_zero := inv_zero
  natCast_zero := natCast_zero
  natCast_succ := natCast_succ
  intCast_ofNat := intCast_ofNat
  intCast_negSucc := intCast_negSucc
  nsmul_zero := natCast_mul_zero
  nsmul_succ := natCast_succ_mul
  zsmul_zero' := intCast_mul_zero
  zsmul_succ' := intCast_succ_mul
  zsmul_neg' := intCast_negSucc_mul
  npow_zero _ := rfl
  npow_succ := npowBinRec_succ

/-- A statement about every proof of `FieldLaws` holds if it holds for `field_laws` (proofs of a `Prop` are equal):
the known answers stated `∀ laws : E4.FieldLaws, …` are evaluated at `field_laws`. -/
theorem forall_fieldLaws {P : FieldLaws → Prop} (h : P field_laws) (i : FieldLaws) : P i := h

end E4
end Fields.BabyBear
