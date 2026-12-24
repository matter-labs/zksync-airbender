module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Frame
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressPorts
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressCarries
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressGuards

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem equation_zero (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) (conditions : Conditions mode args) (i : Fin 43) :
    ((equations setup).get ⟨i.val,by change i.val < 43; exact i.isLt⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  fin_cases i
  · exact booleans_zero setup mode s args output ⟨0,by decide⟩ (by decide)
  · exact addressZero1 setup mode s args output
  · exact addressZero2 setup mode s args output
  · exact definitions_zero setup _ ⟨3,by decide⟩ (by decide)
  · exact addressZero4 setup mode s args output
  · exact definitions_zero setup _ ⟨5,by decide⟩ (by decide)
  · exact addressZero6 setup mode s args output
  · exact definitions_zero setup _ ⟨7,by decide⟩ (by decide)
  · exact addressZero8 setup mode s args output
  · exact addressZero9 setup mode s args output conditions
  · exact definitions_zero setup _ ⟨10,by decide⟩ (by decide)
  · exact addressZero11 setup mode s args output conditions
  · exact definitions_zero setup _ ⟨12,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨13,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨14,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨15,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨16,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨17,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨18,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨19,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨20,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨21,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨22,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨23,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨24,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨25,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨26,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨27,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨28,by decide⟩ (by decide)
  · exact definitions_zero setup _ ⟨29,by decide⟩ (by decide)
  · exact frame_zero setup mode s args output ⟨30,by decide⟩ (by decide)
  · exact frame_zero setup mode s args output ⟨31,by decide⟩ (by decide)
  · exact frame_zero setup mode s args output ⟨32,by decide⟩ (by decide)
  · exact frame_zero setup mode s args output ⟨33,by decide⟩ (by decide)
  · exact booleans_zero setup mode s args output ⟨34,by decide⟩ (by decide)
  · exact booleans_zero setup mode s args output ⟨35,by decide⟩ (by decide)
  · exact booleans_zero setup mode s args output ⟨36,by decide⟩ (by decide)
  · exact booleans_zero setup mode s args output ⟨37,by decide⟩ (by decide)
  · exact booleans_zero setup mode s args output ⟨38,by decide⟩ (by decide)
  · exact booleans_zero setup mode s args output ⟨39,by decide⟩ (by decide)
  · exact frame_zero setup mode s args output ⟨40,by decide⟩ (by decide)
  · exact frame_zero setup mode s args output ⟨41,by decide⟩ (by decide)
  · exact frame_zero setup mode s args output ⟨42,by decide⟩ (by decide)

theorem equations_zero (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) (conditions : Conditions mode args) :
    ∀ e ∈ FlatOperation.constraints (Airbender.SubwordMemory.importedConstraints setup),
      e.eval (Verification.environment (assignment mode s args output)) = 0 := by
  intro e member
  obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
  have fits : i < 43 := by change i < 43 at bound; exact bound
  exact equation_zero setup mode s args output conditions ⟨i,fits⟩

theorem native_of_model (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) (conditions : Conditions mode args) :
    ∃ physical, Holds Captures.SubwordMemory.imported.circuit physical ∧
      PlacementAgreement Captures.SubwordMemory.imported.circuit physical (assignment mode s args output) :=
  NativeExtension.SubwordMemory.native_of_equations setup _ (equations_zero setup mode s args output conditions)

end Airbender.Compiler.CPUCompleteness.SubwordMemory
