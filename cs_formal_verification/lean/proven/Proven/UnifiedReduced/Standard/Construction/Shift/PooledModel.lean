module
public import Proven.UnifiedReduced.Standard.Construction.Shift.Equations
public import Proven.UnifiedReduced.Standard.Construction.Binary.PooledModel

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Shift
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def target (profile : Profile) (mode : Mode) (args : Arguments) (i : Fin 5) : Vector (ZMod profile.modulus) 10 :=
  if i.val = 0 then
    #v[((Binary.byte (readSecond mode args) 0).toNat : Nat), ((Binary.byte (readSecond mode args) 1).toNat : Nat),
      helper mode args,0,0,0,0,0,0,8]
  else
    let j : Fin 4 := ⟨i.val - 1, by have bound := i.isLt; omega⟩
    #v[j.val, ((Binary.byte args.first j).toNat : Nat), amount mode args, mode.tag,
      part mode args j 0,part mode args j 1,part mode args j 2,part mode args j 3,0,9]

attribute [local simp] assignment Bytes.materialize Bytes.symbols Bytes.payload Expression.eval
  Verification.environment Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns
  Modular.FrameConstruction.coordinate Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub
  Arithmetic.word raw Binary.raw target helperArguments amount

theorem query (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile mode s args))) =
        (target profile mode args i).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup, Vector.toList]
  all_goals op_index
  all_goals simp
  all_goals first
    | exact source_byte _ _ _ _ _ _
    | constructor <;> exact source_byte _ _ _ _ _ _

end Airbender.UnifiedReduced.Standard.Construction.Shift
