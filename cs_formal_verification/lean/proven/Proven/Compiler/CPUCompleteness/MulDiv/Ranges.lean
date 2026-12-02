module
public import Proven.Compiler.CPUCompleteness.MulDiv.Views
public import Proven.Compiler.CPUCompleteness.MulDiv.Natural

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem cast_u16 (value : Nat) (bound : value < 65536) : (value : F).val < 65536 := by
  rw [ZMod.val_natCast_of_lt (lt_trans bound (by decide : 65536 < babyBearModulus))]
  exact bound

theorem cast_u19 (value : Nat) (bound : value < 524288) : (value : F).val < 524288 := by
  rw [ZMod.val_natCast_of_lt (lt_trans bound (by decide : 524288 < babyBearModulus))]
  exact bound

theorem comparison_bound (mode : Mode) (args : Arguments) : comparison mode args < 4294967296 :=
  Nat.mod_lt _ (by decide)

theorem range_bounds (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (pcFits : s.pc+4 < 4294967296) :
    ∀ i : Fin 8, ((rangeValues (assignment mode s args))[i.val]).val < 65536 := by
  intro i
  fin_cases i
  · exact cast_u16 _ (output_bound mode args).1
  · exact cast_u16 _ (output_bound mode args).2
  · exact cast_u16 _ (extra_bound mode args).1
  · exact cast_u16 _ (extra_bound mode args).2
  · exact cast_u16 _ (Nat.mod_lt _ (by decide))
  · apply cast_u16
    have bound := comparison_bound mode args
    omega
  · exact cast_u16 _ (Nat.mod_lt _ (by decide))
  · apply cast_u16
    omega

end Airbender.Compiler.CPUCompleteness.MulDiv
