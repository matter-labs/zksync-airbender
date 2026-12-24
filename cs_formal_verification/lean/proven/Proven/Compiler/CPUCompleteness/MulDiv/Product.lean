module
public import Proven.Compiler.CPUCompleteness.MulDiv.Roles
public import Proven.Compiler.CPUCompleteness.MulDiv.Definitions
public import Proven.Compiler.CPUCompleteness.MulDiv.ProductFields

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem products_zero (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (i : Fin 4) :
    (equations.get ⟨22+i.val,by have bound := i.isLt; change 22+i.val < 43; omega⟩).eval
      (Verification.environment (assignment mode s args)) = 0 := by
  have law := product_fields (qword mode args) (dword args) (rword mode args) i
  fin_cases i
  all_goals dsimp only [equations]
  all_goals op_index
  all_goals norm_num only [Int.cast_ofNat,Int.cast_negSucc,Airbender.Expression.eval,Verification.environment,
    Artifact.signedCoefficient,CircuitField.signedScalar,CircuitField.canonical,CircuitField.montgomeryInverse,
    CircuitField.babyBear,Coefficient.canonical,Fp.ofNat,montgomeryInverse,babyBearModulus]
  all_goals simp only [role45,role46,role47,role48,role49,role50,role51,role52,role53,role54]
  all_goals dsimp only [assignment,materialize,primary]
  all_goals dsimp only [productResidual] at law
  all_goals dsimp only [low,high,carries]
  all_goals linear_combination law

end Airbender.Compiler.CPUCompleteness.MulDiv
