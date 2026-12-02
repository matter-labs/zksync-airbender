module
public import Proven.UnifiedReduced.Standard.Construction.Nop.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Modular.FrameConstruction
set_option warningAsError true

def symbols (profile : Profile) (i : Nat) : Expression (ZMod profile.modulus) :=
  if i ∈ Modular.FrameConstruction.columns then .var ⟨coordinate i⟩ else
  if i ∈ [48,49,50,51] then .var ⟨i⟩ else
  if i = 4 ∨ i = 19 then .const 1 else
  if i = 78 then .const babyBearModulus else .const 0

def check (profile : Profile) : Bool :=
  (List.range 120).all (fun i =>
    let e := (Modular.FrameConstruction.equations profile)[i]?.getD (.const 0)
    (Compiler.CleanExpression.inputs (substitute (symbols profile) e)).all (fun j => decide (j < 137)) &&
      (Compiler.CleanExpression.inputs (Nop.residual profile i)).all (fun j => decide (j < 137)) &&
      Compiler.equal (Compiler.CleanExpression.polynomial Nop.slot (substitute (symbols profile) e))
        (Compiler.CleanExpression.polynomial Nop.slot (Nop.residual profile i)))

def materialize (profile : Profile) (bank : Nat → ZMod profile.modulus) : Nat → ZMod profile.modulus :=
  fun i => (symbols profile i).eval (Verification.environment bank)

end Airbender.UnifiedReduced.Standard.Construction.CSR
