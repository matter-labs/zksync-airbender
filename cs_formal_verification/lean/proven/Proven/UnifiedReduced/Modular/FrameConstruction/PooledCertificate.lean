module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Certificate
public import Proven.UnifiedReduced.Modular.Completeness

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open Compiler AddSub.Modular
set_option warningAsError true
set_option maxRecDepth 32768

def pooledLookup (profile : Standard.Profile) (rom : Nat → BitVec 32) (i : Fin 5) :
    Lookup (ZMod profile.modulus) :=
  match profile with
  | .babyBear => (FlatOperation.lookups (UnifiedReduced.importedConstraints (Setup.tableWith rom))).get
      ⟨13 + i.val, show 13 + i.val < 18 from by omega⟩
  | .proth120 => (FlatOperation.lookups (Proth120.importedConstraints (Proth120.tableWith rom))).get
      ⟨15 + i.val, show 15 + i.val < 20 from by omega⟩

def expressionCheck {p : Nat} [Fact p.Prime] (op : Opcode) (e : Expression (ZMod p)) : Bool :=
  (CleanExpression.inputs e).all (fun j => decide (j < 137)) &&
    ((CleanExpression.inputs (substitute (symbolicFrame op) e)).all (fun j => decide (j < 274)) &&
      (CleanExpression.inputs (substitute (symbolicBase op) e)).all (fun j => decide (j < 274)) &&
      equal (CleanExpression.polynomial slot (substitute (symbolicFrame op) e))
        (CleanExpression.polynomial slot (substitute (symbolicBase op) e)))

def pooledCheck (profile : Standard.Profile) (rom : Nat → BitVec 32) (op : Opcode) : Bool :=
  (List.finRange 5).all (fun i => (pooledLookup profile rom i).entry.toList.all (expressionCheck op))

theorem pooled_checked (profile : Standard.Profile) (rom : Nat → BitVec 32) (op : Opcode) :
    pooledCheck profile rom op = true := by
  cases profile <;> cases op <;> kernel_rfl

end Airbender.UnifiedReduced.Modular.FrameConstruction
