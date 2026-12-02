module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Booleans
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Retained

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem addressZero8 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) :
    ((equations setup).get ⟨8,by change 8 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  have quarters := congrArg (fun n : Nat => (n : F)) (cell_quarters args)
  push_cast at quarters
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  dsimp only [assignment,materialize]
  rw [show primary mode s args output 40 = ((cell args%65536/4 : Nat) : F) from rfl]
  linear_combination (cell_mux mode s args output).1+quarters

theorem addressZero9 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) (conditions : Conditions mode args) :
    ((equations setup).get ⟨9,by change 9 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  rw [assignment_primary mode s args output 11 (by decide) (by decide), assignment_primary mode s args output 35 (by decide) (by decide)]
  cases byte : mode.byte
  · have zero := conditions.halfAligned byte
    norm_num [primary,byte,zero]
  · norm_num [primary,byte]

theorem addressZero11 (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) (conditions : Conditions mode args) :
    ((equations setup).get ⟨11,by change 11 < 43; decide⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  dsimp only [equations]
  op_index
  norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  rw [assignment_primary mode s args output 10 (by decide) (by decide), assignment_primary mode s args output 41 (by decide) (by decide)]
  cases store : mode.store
  · norm_num [primary,store]
  · have zero := conditions.storeRam store
    norm_num [primary,store,zero]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
