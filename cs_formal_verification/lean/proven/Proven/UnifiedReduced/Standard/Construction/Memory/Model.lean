module
public import Proven.UnifiedReduced.Standard.Construction.Control.FieldLaws

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Modular.FrameConstruction
open _root_.Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option maxRecDepth 32768

def romGate (store : Bool) : Expression (ZMod p) := if store then .const 0 else v 54

def symbols (profile : Profile) (store : Bool) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i = 6 ∧ store = false then .const 0 else
  if i = 7 ∧ store = true then .const 0 else
  if i = 38 then (if store then v 6 else v 57) else
  if i = 39 then (if store then .const 0 else v 58) else
  if i = 44 then (if store then v 57 else v 7) else
  if i = 45 then (if store then v 58 else .const 0) else
  if i ∈ Modular.FrameConstruction.columns then v (coordinate i) else
  if i ∈ [8,9,36,37,42,43,48,49,50,51,52,53,54,57,58,74] then v i else
  if i = 4 then .const 1 else
  if i = 28 then .const (if store then 0 else 1) else
  if i = 29 then .const (if store then 1 else 0) else
  if i = 78 then add (mul (mul (word 36) (word 42)) (.const (4294967296 : ZMod profile.modulus)⁻¹))
    (.const babyBearModulus) else
  if i = 80 then sub (add (mul (.const 65536) (v 54)) (v 58)) (.const profile.romLimbs) else
  if i = 81 then romGate store else
  if i = 82 then mul (.const 34) (romGate store) else
  if i = 83 then mul (romGate store) (word 57) else
  if i = 84 then mul (romGate store) (v 50) else
  if i = 85 then mul (romGate store) (v 51) else .const 0

def residual (profile : Profile) (store : Bool) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i = 30 then sub (sub (add (v 36) (v 8)) (v 57)) (mul (.const 65536) (v 52)) else
  if i = 31 then sub (sub (add (add (v 37) (v 9)) (v 52)) (v 58)) (mul (.const 65536) (v 53)) else
  if i = 37 ∨ i = 38 then (if store then v 54 else .const 0) else
  if i = 40 then mul (if store then .const 1 else sub (.const 1) (v 54)) (sub (v 50) (v 42)) else
  if i = 41 then mul (if store then .const 1 else sub (.const 1) (v 54)) (sub (v 51) (v 43)) else
  if i = 42 then (if store then .const 0 else sub (mul (.const 4) (v 74)) (v 57)) else
  if i = 43 then (if store then sub (mul (.const 4) (v 74)) (v 57) else .const 0) else
  if 110 ≤ i ∧ i < 113 then mul (v (52 + (i - 110))) (sub (v (52 + (i - 110))) (.const 1)) else
  if i = 115 then (if store then .const 0 else mul (v 54) (sub (v 54) (.const 1))) else
  Nop.residual profile i

def check (profile : Profile) (store : Bool) : Bool :=
  (List.range 120).all (fun i =>
    let e := (Modular.FrameConstruction.equations profile)[i]?.getD (.const 0)
    (Compiler.CleanExpression.inputs (substitute (symbols profile store) e)).all (fun j => decide (j < 137)) &&
      (Compiler.CleanExpression.inputs (residual profile store i)).all (fun j => decide (j < 137)) &&
      Compiler.equal (Compiler.CleanExpression.polynomial Nop.slot (substitute (symbols profile store) e))
        (Compiler.CleanExpression.polynomial Nop.slot (residual profile store i)))

def materialize (profile : Profile) (store : Bool) (bank : Nat → ZMod profile.modulus) : Nat → ZMod profile.modulus :=
  fun i => (symbols profile store i).eval (Verification.environment bank)

end Airbender.UnifiedReduced.Standard.Construction.Memory
