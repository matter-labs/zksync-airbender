module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Booleans
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Retained

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem addressZero1 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨1,by change 1 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  rw [assignment_primary mode s args output 10 (by decide) (by decide), assignment_primary mode s args output 21 (by decide) (by decide), assignment_primary mode s args output 6 (by decide) (by decide), assignment_primary mode s args output 27 (by decide) (by decide), assignment_primary mode s args output 7 (by decide) (by decide)]
  cases store : mode.store
  all_goals norm_num [primary,store]

theorem addressZero2 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨2,by change 2 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  rw [assignment_primary mode s args output 10 (by decide) (by decide), assignment_primary mode s args output 22 (by decide) (by decide), assignment_primary mode s args output 28 (by decide) (by decide)]
  cases store : mode.store
  all_goals norm_num [primary,store]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
