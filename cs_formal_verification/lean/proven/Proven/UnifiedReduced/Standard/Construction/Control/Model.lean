module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
open _root_.Airbender.UnifiedReduced.Standard.Construction.Arithmetic
set_option warningAsError true
set_option maxRecDepth 32768

inductive Family where | jal | jalr | branch
  deriving DecidableEq

def Family.selector : Family → Nat | .jal => 21 | .jalr => 22 | .branch => 24

def discarded (family : Family) (zero : Bool) : Bool := if family = .branch then true else zero

def symbols (profile : Profile) (family : Family) (zero : Bool) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i = 23 then .const 0 else
  if i = 21 then .const (if family = .jal then 1 else 0) else
  if i = 22 then .const (if family = .jalr then 1 else 0) else
  if i = 24 then .const (if family = .branch then 1 else 0) else
  if i = 25 then .const (if discarded family zero then 1 else 0) else
  if i = 50 then (if discarded family zero then .const 0 else v 74) else
  if i = 51 then (if discarded family zero then .const 0 else v 75) else
  if i = 60 ∨ i = 96 then v 43 else
  if i = 79 then (if family = .branch then v 59 else .const 0) else
  Comparison.symbols profile i

def incrementLow (family : Family) : Expression (ZMod p) :=
  if family = .branch then add (mul (v 59) (v 8)) (mul (.const 4) (sub (.const 1) (v 59))) else v 8

def incrementHigh (family : Family) : Expression (ZMod p) :=
  if family = .branch then mul (v 59) (v 9) else v 9

def residual (profile : Profile) (family : Family) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i = 12 then
    if family = .branch then sub (sub (add (v 74) (v 42)) (v 36)) (mul (.const 65536) (v 52))
    else sub (sub (add (.const 4) (v 0)) (v 74)) (mul (.const 65536) (v 52)) else
  if i = 13 then
    if family = .branch then sub (sub (add (add (v 75) (v 43)) (v 52)) (v 37)) (mul (.const 65536) (v 53))
    else sub (sub (add (v 1) (v 52)) (v 75)) (mul (.const 65536) (v 53)) else
  if i = 16 then sub (sub (add (if family = .jalr then v 36 else v 0) (incrementLow family)) (v 64))
    (mul (.const 65536) (v 54)) else
  if i = 17 then sub (sub (add (add (if family = .jalr then v 37 else v 1) (incrementHigh family)) (v 54)) (v 31))
    (mul (.const 65536) (v 55)) else
  if i = 18 then mul (if family = .branch then v 59 else .const 1) (v 56) else
  if 110 ≤ i ∧ i < 115 then mul (v (52 + (i - 110))) (sub (v (52 + (i - 110))) (.const 1)) else
  if i = 85 ∨ i = 86 then .const 0 else Nop.residual profile i

def check (profile : Profile) (family : Family) (zero : Bool) : Bool :=
  (List.range 120).all (fun i =>
    let e := (Modular.FrameConstruction.equations profile)[i]?.getD (.const 0)
    (Compiler.CleanExpression.inputs (substitute (symbols profile family zero) e)).all (fun j => decide (j < 137)) &&
      (Compiler.CleanExpression.inputs (residual profile family i)).all (fun j => decide (j < 137)) &&
      Compiler.equal (Compiler.CleanExpression.polynomial Nop.slot (substitute (symbols profile family zero) e))
        (Compiler.CleanExpression.polynomial Nop.slot (residual profile family i)))

def materialize (profile : Profile) (family : Family) (zero : Bool) (bank : Nat → ZMod profile.modulus) : Nat → ZMod profile.modulus :=
  fun i => (symbols profile family zero i).eval (Verification.environment bank)

end Airbender.UnifiedReduced.Standard.Construction.Control
