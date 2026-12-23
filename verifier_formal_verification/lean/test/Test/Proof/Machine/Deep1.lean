module
public import Test.Proof.Machine.Image

@[expose] public section

/-! The root of `Expected.runs`' run 1's 33-level path, evaluated in the kernel (one module per run: the module
budget). -/

namespace RV.Checks
open Spec

theorem deep_root1 : merkleRoot (blake5 (wOf (Expected.runs[1]'(by decide)))) (Expected.runs[1]'(by decide)).deepPath =
    (Expected.runs[1]'(by decide)).deepRoot := by
  decide +kernel

end RV.Checks
