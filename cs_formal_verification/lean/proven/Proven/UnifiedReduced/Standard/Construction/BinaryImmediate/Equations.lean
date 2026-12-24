module
public import Proven.UnifiedReduced.Standard.Construction.BinaryImmediate.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem low_assembly (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (Bytes.low true).eval (Verification.environment (s.frame.apply (raw mode args))) =
      (raw mode args 50 : ZMod profile.modulus) := by
  exact Binary.low_assembly profile mode s (helperArguments args)

theorem high_assembly (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) :
    (Bytes.high true).eval (Verification.environment (s.frame.apply (raw mode args))) =
      (raw mode args 51 : ZMod profile.modulus) := by
  exact Binary.high_assembly profile mode s (helperArguments args)

theorem equations (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile mode s args)) = 0 :=
  Bytes.equations profile true s.frame (raw mode args) (s.valid profile)
    (low_assembly profile mode s args) (high_assembly profile mode s args) setup

theorem first_byte (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) (i : Fin 4) :
    (Bytes.sourceByte profile true i).eval (Verification.environment (s.frame.apply (raw mode args))) =
      ((Binary.byte args.first i).toNat : ZMod profile.modulus) := by
  fin_cases i
  · rfl
  · exact Binary.source_byte profile mode s (helperArguments args) true 1
  · rfl
  · exact Binary.source_byte profile mode s (helperArguments args) true 3

theorem second_byte (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) (i : Fin 4) :
    (Bytes.sourceByte profile false i).eval (Verification.environment (s.frame.apply (raw mode args))) = 0 := by
  fin_cases i
  all_goals first
    | rfl
    | dsimp [Bytes.sourceByte, Arithmetic.v, Arithmetic.mul, Arithmetic.sub, Arithmetic.add]
      simp [Expression.eval, Verification.environment, Frame.apply, raw]

end Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
