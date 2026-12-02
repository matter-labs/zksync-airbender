module
public import Proven.Compiler.CPUCompleteness.MulDiv.FramePC
public import Proven.Compiler.CPUCompleteness.MulDiv.FrameClock
public import Proven.Compiler.CPUCompleteness.MulDiv.FrameBorrows
public import Proven.Compiler.CPUCompleteness.MulDiv.Booleans
public import Proven.Compiler.CPUCompleteness.MulDiv.Product
public import Proven.Compiler.CPUCompleteness.MulDiv.DivisionZero

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Every captured scalar equation is derived from arbitrary full-width
    architectural operands, including division by zero. -/
theorem equations_zero (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∀ e ∈ equations, e.eval (Verification.environment (assignment mode s args)) = 0 := by
  intro e member
  obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
  change i < 43 at bound
  interval_cases i
  · exact booleanZero0 mode s args
  · exact definitions_zero (primary mode s args) ⟨1,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨2,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨3,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨4,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨5,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨6,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨7,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨8,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨9,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨10,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨11,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨12,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨13,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨14,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨15,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨16,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨17,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨18,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨19,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨20,by decide⟩ (by decide)
  · exact definitions_zero (primary mode s args) ⟨21,by decide⟩ (by decide)
  · exact products_zero mode s args ⟨0,by decide⟩
  · exact products_zero mode s args ⟨1,by decide⟩
  · exact products_zero mode s args ⟨2,by decide⟩
  · exact products_zero mode s args ⟨3,by decide⟩
  · exact comparisonZero26 mode s args
  · exact comparisonZero27 mode s args
  · exact zero_divisor_equations mode s args ⟨0,by decide⟩
  · exact zero_divisor_equations mode s args ⟨1,by decide⟩
  · exact zero_divisor_equations mode s args ⟨2,by decide⟩
  · exact zero_divisor_equations mode s args ⟨3,by decide⟩
  · exact frameZero32 mode s args
  · exact frameZero33 mode s args
  · exact frameZero34 mode s args
  · exact frameZero35 mode s args
  · exact booleanZero36 mode s args
  · exact booleanZero37 mode s args
  · exact booleanZero38 mode s args
  · exact booleanZero39 mode s args
  · exact frameZero40 mode s args
  · exact frameZero41 mode s args
  · exact frameZero42 mode s args

theorem native_of_model (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) :
    ∃ physical, Holds Captures.MulDiv.imported.circuit physical ∧
      PlacementAgreement Captures.MulDiv.imported.circuit physical (assignment mode s args) :=
  NativeExtension.MulDiv.native_of_equations _ (equations_zero mode s args)

end Airbender.Compiler.CPUCompleteness.MulDiv
