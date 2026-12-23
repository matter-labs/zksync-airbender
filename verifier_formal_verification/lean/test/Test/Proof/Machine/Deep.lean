module
public import Test.Proof.Machine.Deep0
public import Test.Proof.Machine.Deep1
public import Test.Proof.Machine.Deep2
public import Test.Proof.Machine.Deep3

@[expose] public section

/-! The roots of the 33-level paths of `Expected.runs` (`Deep0.lean` … `Deep3.lean`). -/

namespace RV.Checks
open Spec

theorem deep_roots : ∀ r ∈ Expected.runs, merkleRoot (blake5 (wOf r)) r.deepPath = r.deepRoot := by
  intro r hr
  have e : Expected.runs = [Expected.runs[0]'(by decide), Expected.runs[1]'(by decide),
    Expected.runs[2]'(by decide), Expected.runs[3]'(by decide)] := rfl
  rw [e] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact deep_root0
  · exact deep_root1
  · exact deep_root2
  · exact deep_root3

end RV.Checks
