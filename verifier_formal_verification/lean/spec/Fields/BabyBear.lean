module
public import Fields.BabyBear.Defs
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # BabyBear's quartic extension is a field

`E4` with the operations of `Fields/BabyBear/Defs.lean` is a Mathlib `Field`, `E4.field laws`, given its laws
`laws : E4.FieldLaws` (a claim, proven in `proof/Proof/Fields/BabyBear/`): whatever needs the field takes `laws` as an
argument. The other operations a `Field` carries are set here, computable and cheap, so that the kernel evaluates
them fast: casts are constants, `x ^ n` is by squaring.

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Fields.BabyBear

/-- `p` is prime, so `F` is a field too (Mathlib's, given `Fact p.Prime`). -/
def PPrime : Prop := p.Prime

namespace E4

/-- The field laws of `E4`, as Mathlib's `Field` states them for the operations of `field` below. -/
structure FieldLaws : Prop where
  add_assoc (a b c : E4) : a + b + c = a + (b + c)
  add_comm (a b : E4) : a + b = b + a
  zero_add (a : E4) : 0 + a = a
  add_zero (a : E4) : a + 0 = a
  neg_add_cancel (a : E4) : -a + a = 0
  sub_eq_add_neg (a b : E4) : a - b = a + -b
  mul_assoc (a b c : E4) : a * b * c = a * (b * c)
  mul_comm (a b : E4) : a * b = b * a
  one_mul (a : E4) : 1 * a = a
  mul_one (a : E4) : a * 1 = a
  zero_mul (a : E4) : 0 * a = 0
  mul_zero (a : E4) : a * 0 = 0
  left_distrib (a b c : E4) : a * (b + c) = a * b + a * c
  right_distrib (a b c : E4) : (a + b) * c = a * c + b * c
  exists_pair_ne : ∃ a b : E4, a ≠ b
  mul_inv_cancel (a : E4) : a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : E4)⁻¹ = 0
  -- casts, `n • a = n * a` and `a ^ n` (by squaring)
  natCast_zero : ((0 : ℕ) : E4) = 0
  natCast_succ (n : ℕ) : ((n + 1 : ℕ) : E4) = n + 1
  intCast_ofNat (n : ℕ) : ((n : ℤ) : E4) = n
  intCast_negSucc (n : ℕ) : (Int.negSucc n : E4) = -((n + 1 : ℕ) : E4)
  nsmul_zero (a : E4) : ((0 : ℕ) : E4) * a = 0
  nsmul_succ (n : ℕ) (a : E4) : ((n + 1 : ℕ) : E4) * a = n * a + a
  zsmul_zero' (a : E4) : ((0 : ℤ) : E4) * a = 0
  zsmul_succ' (n : ℕ) (a : E4) : ((n.succ : ℤ) : E4) * a = (n : ℤ) * a + a
  zsmul_neg' (n : ℕ) (a : E4) : (Int.negSucc n : E4) * a = -((n.succ : ℤ) * a)
  npow_zero (a : E4) : npowBinRec 0 a = 1
  npow_succ (n : ℕ) (a : E4) : npowBinRec (n + 1) a = npowBinRec n a * a

/-- `E4` is a field, given its laws `laws`. -/
abbrev field (laws : FieldLaws) : Field E4 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  inv := (·⁻¹)
  natCast := Nat.cast
  intCast := Int.cast
  div a b := a * b⁻¹
  nsmul n a := (n : E4) * a
  zsmul n a := (n : E4) * a
  npow := npowBinRec
  zpow := zpowRec npowBinRec
  nnratCast q := (q.num : E4) * (q.den : E4)⁻¹
  ratCast q := (q.num : E4) * (q.den : E4)⁻¹
  nnqsmul q a := (q.num : E4) * (q.den : E4)⁻¹ * a
  qsmul q a := (q.num : E4) * (q.den : E4)⁻¹ * a
  zpow_succ' := laws.npow_succ
  __ := laws  -- the laws above, by name

end E4
end Fields.BabyBear
