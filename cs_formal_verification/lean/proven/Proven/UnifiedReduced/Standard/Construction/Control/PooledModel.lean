module
public import Proven.UnifiedReduced.Standard.Construction.Control.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def pooledTarget (profile : Profile) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) : Vector (ZMod profile.modulus) 10 :=
  match i.val with
  | 0 => #v[(difference mode s args % 65536 + difference mode s args / 65536 : Nat), zeroBit mode s args, 0,0,0,0,0,0,0,1]
  | 1 => #v[(readFirst mode args / 65536 : Nat), (readFirst mode args / 65536 / 32768 : Nat), 0,0,0,0,0,0,0,5]
  | 2 => #v[(readSecond mode args / 65536 : Nat), (readSecond mode args / 65536 / 32768 : Nat), 0,0,0,0,0,0,0,5]
  | 3 => #v[(key mode s args : Nat), resolved mode s args, 0,0,0,0,0,0,0,51]
  | _ => #v[(target mode s args % 65536 : Nat), (target mode s args % 65536 / 2 % 2 : Nat), (target mode s args % 65536 - target mode s args % 65536 % 4 : Nat), 0,0,0,0,0,0,2]

attribute [local simp] assignment materialize symbols Expression.eval Verification.environment
  Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate
  Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub Arithmetic.word raw pooledTarget cleanFrame Comparison.symbols discarded
  Modular.FrameConstruction.Parameters.frame key Nat.cast_add Nat.cast_mul

theorem query (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile mode zero s args))) =
        (pooledTarget profile mode s args i).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup]
  all_goals dsimp only [Vector.toList]
  all_goals op_index
  all_goals simp

end Airbender.UnifiedReduced.Standard.Construction.Control
