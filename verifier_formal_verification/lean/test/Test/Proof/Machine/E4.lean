module
public import Fields.BabyBear.Defs
public import Proof.RV.BB
public import Proof.RV.FsCheck.Inj

@[expose] public section

/-! The limbs of `Spec.E4` (`AdjoinRoot`, not computable) by the computable `Fields.BabyBear.E4`: `toE` is a ring map
on the operations `poly4` uses, so `poly4` of an element with known limbs has limbs the kernel computes (`poly4L`). -/

namespace RV.Checks
open Spec

/-- `Fields.BabyBear.E4`, the same limbs as `Spec.ofLimbs` (`c0.c0, c0.c1, c1.c0, c1.c1` of the `field` crate). -/
abbrev L := Fields.BabyBear.E4

noncomputable def toE (a : L) : Spec.E4 := ofLimbs a.c0 a.c1 a.c2 a.c3

theorem toE_mk (a0 a1 a2 a3 : F) : toE ⟨a0, a1, a2, a3⟩ = ofLimbs a0 a1 a2 a3 := rfl

theorem toE_mul_mk (a0 a1 a2 a3 b0 b1 b2 b3 : F) :
    toE (⟨a0, a1, a2, a3⟩ * ⟨b0, b1, b2, b3⟩) = toE ⟨a0, a1, a2, a3⟩ * toE ⟨b0, b1, b2, b3⟩ := by
  rw [toE_mk, toE_mk, ofLimbs_mul]
  show ofLimbs (a0 * b0 + 11 * a1 * b1 + 11 * a2 * b3 + 11 * a3 * b2) (a0 * b1 + a1 * b0 + a2 * b2 + 11 * a3 * b3)
    (a0 * b2 + 11 * a1 * b3 + a2 * b0 + 11 * a3 * b1) (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) = _
  congr 1 <;> ring

theorem toE_mul (a b : L) : toE (a * b) = toE a * toE b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  exact toE_mul_mk a0 a1 a2 a3 b0 b1 b2 b3

theorem toE_add_mk (a0 a1 a2 a3 b0 b1 b2 b3 : F) :
    toE (⟨a0, a1, a2, a3⟩ + ⟨b0, b1, b2, b3⟩) = toE ⟨a0, a1, a2, a3⟩ + toE ⟨b0, b1, b2, b3⟩ := by
  rw [toE_mk, toE_mk, ofLimbs_add]; rfl

theorem toE_add (a b : L) : toE (a + b) = toE a + toE b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  exact toE_add_mk a0 a1 a2 a3 b0 b1 b2 b3

theorem toE_one : toE 1 = 1 := by
  show ofLimbs (1 : F) 0 0 0 = 1
  simp [ofLimbs]

theorem toE_zero : toE 0 = 0 := by
  show ofLimbs (0 : F) 0 0 0 = 0
  simp [ofLimbs]

/-- `y ^ n`, by multiplication. -/
def powL (y : L) : Nat → L
  | 0 => 1
  | n + 1 => powL y n * y

theorem toE_pow (y : L) (n : Nat) : toE (powL y n) = toE y ^ n := by
  induction n with
  | zero => exact toE_one
  | succ n ih => rw [powL, toE_mul, ih]; exact (pow_succ _ _).symm

/-- `coeff4 i` (`COEFFS4`). -/
def coeffL (i : Nat) : L := ⟨(i + 1 : Nat), (2 * i + 3 : Nat), (i ^ 2 : Nat), 7⟩

/-- `∑_{i < n} cᵢ yⁱ`. -/
def sumL (y : L) : Nat → L
  | 0 => 0
  | n + 1 => sumL y n + coeffL n * powL y n

theorem poly4_toE (y : L) : poly4 (toE y) = toE (sumL y 32) := by
  suffices ∀ n, ∑ i ∈ Finset.range n, coeff4 i * toE y ^ i = toE (sumL y n) from this 32
  intro n
  induction n with
  | zero => simp [sumL, toE_zero]
  | succ n ih => rw [Finset.sum_range_succ, ih, sumL, toE_add, toE_mul, toE_pow]; rfl

theorem toE_inj {a b : L} (h : toE a = toE b) : a = b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  obtain ⟨h0, h1, h2, h3⟩ := ofLimbs_inj h
  simp_all

end RV.Checks
