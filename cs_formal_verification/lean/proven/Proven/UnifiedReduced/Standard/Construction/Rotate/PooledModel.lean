module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.Equations
public import Proven.UnifiedReduced.Standard.Construction.Binary.PooledModel

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def target (profile : Profile) (kind : Fin 4) (args : Arguments) (i : Fin 5) : Vector (ZMod profile.modulus) 10 :=
  if i.val = 0 then #v[0,0,0,0,0,0,0,0,0,3]
  else
    let j : Fin 4 := ⟨i.val - 1, by have bound := i.isLt; omega⟩
    #v[((Binary.byte args.first j).toNat : Nat), ((Binary.byte args.second j).toNat : Nat),
      part kind args j 0, part kind args j 1, part kind args j 2, part kind args j 3,0,0,0,47 + kind.val]

attribute [local simp] assignment Bytes.materialize Bytes.symbols Bytes.payload Expression.eval
  Verification.environment Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns
  Modular.FrameConstruction.coordinate Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub
  Arithmetic.word raw Binary.raw target

theorem query (profile : Profile) (rom : Nat → BitVec 32) (kind : Fin 4) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile kind s args))) =
        (target profile kind args i).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup, Vector.toList]
  all_goals op_index
  all_goals simp
  all_goals constructor <;> exact source_byte _ _ _ _ _ _

end Airbender.UnifiedReduced.Standard.Construction.Rotate
