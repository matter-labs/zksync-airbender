module
public import Fields.BabyBear
public import Fields.Proth120

@[expose] public section

/-! # The fields evaluate fast in the kernel

Through the `Field`s (each operation written for any field `K`, then applied to ours), as the protocol's
algorithms use them: inverses, large powers (by squaring), casts of large numbers.

Each `Prop` below without parameters is a claim (`safety/SpecClaims.lean` says exactly what a claim is): the build
fails unless a theorem of `proof/` states it exactly (`safety/SpecProofSplit.lean`, R-complete). -/

namespace Fields.Checks
open Fields.BabyBear (E4)
open Fields.Proth120 (QPrime)

-- each claim holds for any proof of the field's laws, `laws` or `qPrime`, and evaluates through the `Field` it gives
def BabyBear : Prop := ∀ laws : E4.FieldLaws, letI := E4.field laws
  (fun (K : Type) [Field K] (x : K) => x * x⁻¹) BabyBear.E4 ⟨1, 2, 3, 4⟩ = 1 ∧
  -- `(5αβ)⁻¹ = β/55`, since `(αβ)² = 11α`
  (fun (K : Type) [Field K] (x : K) => x⁻¹) BabyBear.E4 ⟨0, 0, 0, 5⟩ = ⟨0, 0, 512467689, 0⟩ ∧
  -- `x ^ (p⁴ - 1) = 1` (Fermat in `E4`), `x⁻³·x³ = 1`, `x / x = 1`
  (fun (K : Type) [Field K] (x : K) => x ^ (BabyBear.p ^ 4 - 1)) BabyBear.E4 ⟨1, 2, 3, 4⟩ = 1 ∧
  (fun (K : Type) [Field K] (x : K) => x ^ (-3 : ℤ) * x ^ (3 : ℤ) * (x / x)) BabyBear.E4 ⟨1, 2, 3, 4⟩ = 1 ∧
  (fun (K : Type) [Field K] (n : ℕ) (z : ℤ) => ((n : K), (z : K))) BabyBear.E4 (2 ^ 200) (-2 ^ 200) =
    (⟨1325089768, 0, 0, 0⟩, ⟨688176153, 0, 0, 0⟩)

def Proth120 : Prop := ∀ qPrime : QPrime, letI := Proth120.field qPrime
  (fun (K : Type) [Field K] (x : K) => (x * x⁻¹, x ^ (Proth120.q - 1))) Proth120.F 3 = (1, 1)

end Fields.Checks
