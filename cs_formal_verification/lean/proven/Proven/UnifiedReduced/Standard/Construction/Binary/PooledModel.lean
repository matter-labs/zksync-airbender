module
public import Proven.UnifiedReduced.Standard.Construction.Binary.Fields
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def target (profile : Profile) (mode : Mode) (args : Arguments) (i : Fin 5) : Vector (ZMod profile.modulus) 10 :=
  if h : i.val = 0 then #v[0,0,0,0,0,0,0,0,0,3]
  else
    let j : Fin 4 := ⟨i.val - 1, by have bound := i.isLt; omega⟩
    #v[((byte args.first j).toNat : Nat), ((byte args.second j).toNat : Nat), resultByte mode args j,
      0,0,0,0,0,0,mode.tag]

attribute [local simp] assignment Bytes.materialize Bytes.symbols Bytes.payload Expression.eval
  Verification.environment Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns
  Modular.FrameConstruction.coordinate Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub
  Arithmetic.word raw target

theorem query (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile mode s args))) =
        (target profile mode args i).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup]
  all_goals dsimp only [Vector.toList]
  all_goals op_index
  all_goals simp
  all_goals constructor <;> exact source_byte _ _ _ _ _ _

end Airbender.UnifiedReduced.Standard.Construction.Binary
