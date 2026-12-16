module
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # BabyBear and its quartic extension: the definitions

`p = 2^31 - 2^27 + 1` and `E4 = F[α, β]`, `α² = 11`, `β² = α` (`field/src/baby_bear/`, `path:line` at
`av_gkr_compiler@8c24e61e9`). `Fields/BabyBear.lean` makes `E4` a field with exactly these operations. -/

namespace Fields.BabyBear

/-- BabyBear's prime `p = 2^31 - 2^27 + 1` (`base.rs:21`). -/
abbrev p : Nat := 2013265921
abbrev F := ZMod p

/-- The quartic extension: the coefficients of `1, α, β, αβ`, in that order (`ext4.rs:44-55`). -/
structure E4 where
  (c0 c1 c2 c3 : F)
deriving DecidableEq

namespace E4

instance : Zero E4 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One E4 := ⟨⟨1, 0, 0, 0⟩⟩
instance : NatCast E4 := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast E4 := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : Add E4 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg E4 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub E4 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
/-- The multiplication table of `ext4.rs:125-129`. -/
instance : Mul E4 := ⟨fun a b => ⟨
  a.c0 * b.c0 + 11 * a.c1 * b.c1 + 11 * a.c2 * b.c3 + 11 * a.c3 * b.c2,
  a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c2 + 11 * a.c3 * b.c3,
  a.c0 * b.c2 + 11 * a.c1 * b.c3 + a.c2 * b.c0 + 11 * a.c3 * b.c1,
  a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩⟩
/-- The inverse through the tower `E2 = F[α]`, `E4 = E2[β]`: `x = A + Bβ` with `A = c0 + c1α`, `B = c2 + c3α` has
`x⁻¹ = (A - Bβ)·N⁻¹`, `N = A² - αB² = n0 + n1α ∈ E2`, and `N⁻¹ = (n0 - n1α)·(n0² - 11n1²)⁻¹`; `0⁻¹ = 0`. -/
instance : Inv E4 := ⟨fun ⟨c0, c1, c2, c3⟩ =>
  let n0 := c0 ^ 2 + 11 * c1 ^ 2 - 22 * c2 * c3
  let n1 := 2 * c0 * c1 - c2 ^ 2 - 11 * c3 ^ 2
  let d := (n0 ^ 2 - 11 * n1 ^ 2)⁻¹
  let m0 := n0 * d    -- N⁻¹ = m0 + m1α
  let m1 := -n1 * d
  ⟨c0 * m0 + 11 * c1 * m1, c0 * m1 + c1 * m0, -(c2 * m0 + 11 * c3 * m1), -(c2 * m1 + c3 * m0)⟩⟩

end E4
end Fields.BabyBear
