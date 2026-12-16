module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Views
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressField

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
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

theorem range_bounds (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (output : BitVec 32) (pcFits : s.pc+4 < 4294967296) :
    ∀ i : Fin 5, ((rangeValues (assignment mode s args output))[i.val]).val < 65536 := by
  intro i
  fin_cases i
  · change (assignment mode s args output 40).val < 65536
    rw [assignment_primary mode s args output 40 (by decide) (by decide)]
    change (((cell args%65536/4 : Nat) : F)).val < 65536
    apply cast_u16
    have bound := Nat.mod_lt (cell args) (by decide : 0 < 65536)
    omega
  · change (assignment mode s args output 13).val < 65536
    rw [assignment_primary mode s args output 13 (by decide) (by decide)]
    change ((((s.pc+4)%65536 : Nat) : F)).val < 65536
    exact cast_u16 _ (Nat.mod_lt _ (by decide))
  · change (assignment mode s args output 14).val < 65536
    rw [assignment_primary mode s args output 14 (by decide) (by decide)]
    change ((((s.pc+4)/65536 : Nat) : F)).val < 65536
    exact cast_u16 _ (by omega)
  · change (assignment mode s args output 39).val < 65536
    rw [helper_cell]
    exact cast_u16 _ (Nat.mod_lt _ (by decide))
  · change (assignment mode s args output 42).val < 65536
    rw [helper_region]
    exact cast_u16 _ (region_bound args)

end Airbender.Compiler.CPUCompleteness.SubwordMemory
