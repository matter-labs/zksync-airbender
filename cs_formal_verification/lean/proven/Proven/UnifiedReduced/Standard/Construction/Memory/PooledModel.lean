module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Equations
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def gate (profile : Profile) (store : Bool) (args : Arguments) : Nat := if store then 0 else romBit profile args

def pooledTarget (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (args : Arguments) (i : Fin 5) :
    Vector (ZMod profile.modulus) 10 :=
  if i.val = 0 then
    let g := gate profile store args
    let out := output profile store rom args
    #v[(g * address args : Nat), (g * (out.toNat % 65536) : Nat), (g * (out.toNat / 65536) : Nat),
      0,0,0,0,0,0,(34 * g : Nat)]
  else #v[0,0,0,0,0,0,0,0,0,0]

theorem address_field (profile : Profile) (args : Arguments) :
    (address args : ZMod profile.modulus) = (address args % 65536 : Nat) + 65536 * (address args / 65536 : Nat) := by
  have eqn := congrArg (fun n : Nat => (n : ZMod profile.modulus)) (Nat.mod_add_div (address args) 65536)
  push_cast at eqn
  exact eqn.symm

attribute [local simp] assignment materialize symbols romGate Expression.eval Verification.environment
  Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate
  Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub Arithmetic.word raw pooledTarget gate
  Nat.cast_mul address_field

theorem query (profile : Profile) (rom : Nat → BitVec 32) (store : Bool)
    (s : Modular.FrameConstruction.Parameters) (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile store rom s args))) =
        (pooledTarget profile store rom args i).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup]
  all_goals dsimp only [Vector.toList]
  all_goals op_index
  all_goals simp [apply_ite]

end Airbender.UnifiedReduced.Standard.Construction.Memory
