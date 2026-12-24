module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def target (profile : Profile) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) : Vector (ZMod profile.modulus) 10 :=
  match i.val with
  | 0 => #v[(difference mode args % 65536 + difference mode args / 65536 : Nat), zeroBit mode args, 0,0,0,0,0,0,0,1]
  | 1 => #v[(args.first.toNat / 65536 : Nat), signFirst args, 0,0,0,0,0,0,0,5]
  | 2 => #v[((right mode args).toNat / 65536 : Nat), signRight mode args, 0,0,0,0,0,0,0,5]
  | 3 => #v[(key mode args : Nat), result mode args, 0,0,0,0,0,0,0,51]
  | _ => #v[((s.pc + 4) % 65536 : Nat), ((s.pc + 4) % 65536 / 2 % 2 : Nat), cleanLow s, 0,0,0,0,0,0,2]

theorem right_high (profile : Profile) (mode : Mode) (args : Arguments) :
    (((readSecond mode args).toNat / 65536 : Nat) : ZMod profile.modulus) +
      ((readImmediate mode args).toNat / 65536 : Nat) = ((right mode args).toNat / 65536 : Nat) := by
  have h := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (right_limbs mode args).2
  push_cast at h
  exact h

attribute [local simp] assignment materialize symbols Expression.eval Verification.environment
  Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate
  Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub Arithmetic.word raw target cleanFrame
  Modular.FrameConstruction.Parameters.frame key Nat.cast_add Nat.cast_mul right_high

theorem query (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile mode s args))) =
        (target profile mode s args i).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup]
  all_goals dsimp only [Vector.toList]
  all_goals op_index
  all_goals simp

end Airbender.UnifiedReduced.Standard.Construction.Comparison
