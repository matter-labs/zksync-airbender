module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Model
public import Proven.UnifiedReduced.Standard.Artifact

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open Compiler AddSub.Modular
set_option warningAsError true
set_option maxRecDepth 32768

/-- A table is needed only to extract the table-independent scalar assertions. -/
def arithmeticSetup {p : Nat} : Table (ZMod p) (fields 10) where
  name := "frame-arithmetic"
  Contains _ _ := False

def slot (i : Nat) : Fin 274 := Fin.ofNat 274 i

def check (profile : Standard.Profile) (op : Opcode) : Bool :=
  let rows := FlatOperation.constraints (Standard.importedConstraints profile (arithmeticSetup (p := profile.modulus)))
  (List.range 120).all (fun i => if i ∈ exceptional then true else
    let e := rows[i]?.getD (.const 0)
    let left := substitute (symbolicFrame op) e
    let right := substitute (symbolicBase op) e
    (CleanExpression.inputs left).all (fun j => decide (j < 274)) &&
      (CleanExpression.inputs right).all (fun j => decide (j < 274)) &&
      equal (CleanExpression.polynomial slot left) (CleanExpression.polynomial slot right))

end Airbender.UnifiedReduced.Modular.FrameConstruction
