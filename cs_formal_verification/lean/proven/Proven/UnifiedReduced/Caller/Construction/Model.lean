module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Standard Compiler Modular.FrameConstruction
set_option warningAsError true
set_option maxRecDepth 32768

/-- The native delegation caller has only its participation and request selectors. -/
def assignment {p : Nat} : Nat → ZMod p
  | 2 | 30 => 4
  | 32 => 8
  | 4 | 18 | 123 | 124 | 125 => 1
  | _ => 0

def symbols {p : Nat} (i : Nat) : Expression (ZMod p) :=
  if i ∈ Modular.FrameConstruction.columns then .var ⟨coordinate i⟩ else .const (assignment i)

def slot (i : Nat) : Fin 137 := Fin.ofNat 137 i

def residual (profile : Profile) (i : Nat) : Expression (ZMod profile.modulus) :=
  let v := fun j => Expression.var (F := ZMod profile.modulus) ⟨j⟩
  let add := Expression.add (F := ZMod profile.modulus)
  let mul := Expression.mul (F := ZMod profile.modulus)
  let sub := fun a b => add a (mul (.const (-1)) b)
  let delta := sub (add (.const 4) (v 2)) (v 32)
  if i = 8 then v 40 else
  if i = 9 then v 41 else
  if i = 85 then sub (sub (add (.const 4) (v 0)) (v 30)) (mul (.const 65536) (v 122)) else
  if i = 86 then add (sub (v 1) (v 31)) (v 122) else
  if i = 89 then sub (mul (mul (.const profile.clockSquare) delta) delta)
      (mul (.const profile.clockInv) delta) else
  if i = 90 then sub (sub (v 33) (v 3)) (mul (.const profile.clockInv) delta) else
  if i = 116 then mul (v 122) (sub (v 122) (.const 1)) else
  if i = 117 then mul (v 123) (sub (v 123) (.const 1)) else
  if i = 118 then mul (v 124) (sub (v 124) (.const 1)) else
  if i = 119 then mul (v 125) (sub (v 125) (.const 1)) else .const 0

def check (profile : Profile) : Bool :=
  (List.range 120).all (fun i =>
    let e := (Modular.FrameConstruction.equations profile)[i]?.getD (.const 0)
    (CleanExpression.inputs e).all (fun j => decide (j < 137)) &&
      (CleanExpression.inputs (substitute symbols e)).all (fun j => decide (j < 137)) &&
      (CleanExpression.inputs (residual profile i)).all (fun j => decide (j < 137)) &&
      equal (CleanExpression.polynomial slot (substitute symbols e))
        (CleanExpression.polynomial slot (residual profile i)))

end Airbender.UnifiedReduced.Caller.Construction
