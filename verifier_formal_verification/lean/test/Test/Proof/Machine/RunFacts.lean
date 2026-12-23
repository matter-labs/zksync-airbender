module
public import Test.Proof.Machine.Image

@[expose] public section

/-! `RunFacts` of each of `Expected.runs`, evaluated in the kernel. -/

namespace RV.Checks
open Spec

theorem run_facts_of (r : Expected.Run) (h1 : r.x.toNat ≤ P ∧ (∀ i : Fin 4, r.y[i].toNat < BabyBearP) ∧
    r.path.length ≤ 32 ∧ r.deepPath.length = 33 ∧ limbsV (r.v.set 0 (r.v[0] + 1)) ≠ limbsV r.v ∧
    r.root.set 0 (r.root[0] + 1) ≠ r.root ∧ r.out[0] = combine r.x ∧
    (r.out[1].toNat < P ∧ r.out[1].toNat ≠ 0 ∧ r.out[1].toNat % P = polyW Code.COEFFS r.x.toNat % P) ∧
    ∀ i : Fin 4, r.out[2 + i.val].toNat < BabyBearP)
    (h2 : limbsV r.v =
      sumL (limbs (blake5 (wOf r))[0] (blake5 (wOf r))[1] (blake5 (wOf r))[2] (blake5 (wOf r))[3]) 32 ∧
      merkleRoot (blake5 (wOf r)) r.path = r.root ∧
      (r.out[6] = (blake5 (wOf r))[0] ∧ r.out[7] = (blake5 (wOf r))[1]))
    (h3 : limbs r.out[2] r.out[3] r.out[4] r.out[5] = sumL (limbsV r.y) 32) : RunFacts r :=
  ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h2.1, h1.2.2.2.2.1, h2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2, h3, h2.2.2⟩

theorem run_facts : ∀ r ∈ Expected.runs, RunFacts r := by
  intro r hr
  simp only [Expected.runs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    exact run_facts_of _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

end RV.Checks
