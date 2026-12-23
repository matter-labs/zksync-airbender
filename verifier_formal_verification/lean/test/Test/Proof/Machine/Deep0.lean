module
public import Test.Proof.Machine.Image

@[expose] public section

/-! The root of `Expected.runs`' run 0's 33-level path, evaluated in the kernel (one module per run: the module
budget). -/

namespace RV.Checks
open Spec

theorem deep_root0 : merkleRoot (blake5 (wOf (Expected.runs[0]'(by decide)))) (Expected.runs[0]'(by decide)).deepPath =
    (Expected.runs[0]'(by decide)).deepRoot := by
  decide +kernel

end RV.Checks
