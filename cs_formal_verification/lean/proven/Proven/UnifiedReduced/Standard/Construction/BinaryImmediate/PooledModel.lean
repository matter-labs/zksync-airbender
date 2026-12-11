module
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.Equations
public import Proven.UnifiedReduced.Standard.Construction.Binary.PooledModel

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def target (profile : Profile) (mode : Mode) (args : Arguments) (i : Fin 5) : Vector (ZMod profile.modulus) 10 :=
  if i.val = 0 then #v[immediateByte args 1, sign args, 0,0,0,0,0,0,0,3]
  else Binary.target profile mode (helperArguments args) i

attribute [local simp] assignment Bytes.materialize Bytes.symbols Bytes.payload Expression.eval
  Verification.environment Modular.FrameConstruction.Frame.apply Modular.FrameConstruction.columns
  Modular.FrameConstruction.coordinate Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub
  Arithmetic.word raw Binary.raw target Binary.target helperArguments padded_bytes immediateByte

theorem query (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).entry.toList.map
      (Expression.eval (Verification.environment (assignment profile mode s args))) =
        (target profile mode args i).toList := by
  cases profile <;> fin_cases i
  all_goals dsimp only [Modular.FrameConstruction.pooledLookup, Vector.toList]
  all_goals op_index
  all_goals simp
  all_goals constructor
  all_goals first
    | exact first_byte _ _ _ _ _
    | exact second_byte _ _ _ _ _

end Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
