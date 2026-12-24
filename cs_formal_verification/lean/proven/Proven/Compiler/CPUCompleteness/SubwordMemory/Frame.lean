module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.FramePC
public import Proven.Compiler.CPUCompleteness.SubwordMemory.FrameClock
public import Proven.Compiler.CPUCompleteness.SubwordMemory.FrameBorrows

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def frameIndices : List Nat := [30,31,32,33,40,41,42]

theorem frame_zero (setup : Table F (fields 9)) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (output : BitVec 32) (i : Fin 43) (standard : i.val ∈ frameIndices) :
    ((equations setup).get ⟨i.val,by change i.val < 43; exact i.isLt⟩).eval
      (Verification.environment (assignment mode s args output)) = 0 := by
  fin_cases i
  all_goals norm_num [frameIndices] at standard
  · exact frameZero30 setup mode s args output
  · exact frameZero31 setup mode s args output
  · exact frameZero32 setup mode s args output
  · exact frameZero33 setup mode s args output
  · exact frameZero40 setup mode s args output
  · exact frameZero41 setup mode s args output
  · exact frameZero42 setup mode s args output

end Airbender.Compiler.CPUCompleteness.SubwordMemory
