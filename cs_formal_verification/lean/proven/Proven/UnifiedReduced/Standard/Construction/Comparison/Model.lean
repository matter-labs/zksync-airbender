module
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
open Modular.FrameConstruction
open _root_.Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def symbols (profile : Profile) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i ∈ Modular.FrameConstruction.columns then v (coordinate i) else
  if i ∈ [8,9,10,36,37,42,43,48,49,52,53,54,55,56,57,58,59,61,64,74,75] then v i else
  if i = 4 ∨ i = 23 then .const 1 else
  if i = 50 then v 59 else
  if i = 60 then add (v 43) (v 9) else
  if i = 78 then add (mul (mul (word 36) (word 42)) (.const (4294967296 : ZMod profile.modulus)⁻¹))
    (.const babyBearModulus) else
  if i = 82 then .const 1 else
  if i = 83 then add (v 74) (v 75) else
  if i = 84 then v 57 else
  if i = 86 ∨ i = 95 then .const 5 else
  if i = 87 then v 37 else if i = 88 then v 58 else
  if i = 96 then add (v 43) (v 9) else if i = 97 then v 61 else
  if i = 104 then .const 51 else
  if i = 105 then add (add (add (add (v 61) (mul (.const 2) (v 58)))
    (mul (.const 4) (v 53))) (mul (.const 8) (v 57))) (mul (.const 16) (v 10)) else
  if i = 106 then v 59 else
  if i = 113 then .const 2 else if i = 114 then v 64 else
  if i = 115 then v 56 else if i = 116 then v 30 else .const 0

def residual (profile : Profile) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i = 12 then sub (sub (add (add (v 74) (v 42)) (v 8)) (v 36)) (mul (.const 65536) (v 52)) else
  if i = 13 then sub (sub (add (add (add (v 75) (v 43)) (v 9)) (v 52)) (v 37)) (mul (.const 65536) (v 53)) else
  if i = 16 then sub (sub (add (.const 4) (v 0)) (v 64)) (mul (.const 65536) (v 54)) else
  if i = 17 then sub (add (sub (v 1) (v 31)) (v 54)) (mul (.const 65536) (v 55)) else
  if 110 ≤ i ∧ i < 115 then mul (v (52 + (i - 110))) (sub (v (52 + (i - 110))) (.const 1)) else
  if i = 85 ∨ i = 86 then .const 0 else Nop.residual profile i

def check (profile : Profile) : Bool :=
  (List.range 120).all (fun i =>
    let e := (Modular.FrameConstruction.equations profile)[i]?.getD (.const 0)
    (Compiler.CleanExpression.inputs (substitute (symbols profile) e)).all (fun j => decide (j < 137)) &&
      (Compiler.CleanExpression.inputs (residual profile i)).all (fun j => decide (j < 137)) &&
      Compiler.equal (Compiler.CleanExpression.polynomial Nop.slot (substitute (symbols profile) e))
        (Compiler.CleanExpression.polynomial Nop.slot (residual profile i)))

def materialize (profile : Profile) (bank : Nat → ZMod profile.modulus) : Nat → ZMod profile.modulus :=
  fun i => (symbols profile i).eval (Verification.environment bank)

end Airbender.UnifiedReduced.Standard.Construction.Comparison
