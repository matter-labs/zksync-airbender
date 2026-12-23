module
public import Test.Proof.Machine.Image

@[expose] public section

/-! The root of `Expected.runs`' run 2's 33-level path, evaluated in the kernel (one module per run: the module
budget). -/

namespace RV.Checks
open Spec

theorem deep_root2 : merkleRoot (blake5 (wOf (Expected.runs[2]'(by decide)))) (Expected.runs[2]'(by decide)).deepPath =
    (Expected.runs[2]'(by decide)).deepRoot := by
  decide +kernel

end RV.Checks
