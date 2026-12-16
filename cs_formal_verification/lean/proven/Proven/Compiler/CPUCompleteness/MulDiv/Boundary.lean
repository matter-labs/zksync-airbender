module
public import Proven.Compiler.CPUCompleteness.MulDiv.State

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem start_boundary (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) :
    (⟨.mulDiv,assignment mode (parameters before time history rd rs1 rs2)
      (stateArguments before rd rs1 rs2)⟩ : Row babyBearModulus PooledFamily).start =
      PCState.boundary before.pc (clock time) := rfl

theorem finish_boundary (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (pcFits : before.pc.toNat+4 < 4294967296) :
    (⟨.mulDiv,assignment mode (parameters before time history rd rs1 rs2)
      (stateArguments before rd rs1 rs2)⟩ : Row babyBearModulus PooledFamily).finish =
      PCState.boundary (before.pc+4) (clock (time+4)) := by
  have value : (before.pc+4).toNat = before.pc.toNat+4 := by
    rw [BitVec.toNat_add]
    change (before.pc.toNat+4)%4294967296 = _
    exact Nat.mod_eq_of_lt pcFits
  change (⟨(((before.pc.toNat+4)%65536 : Nat),((before.pc.toNat+4)/65536 : Nat)),clock (time+4)⟩ : PCState.State babyBearModulus) = _
  simp only [PCState.boundary,PCState.encode,Arithmetic.limbBase,value]

end Airbender.Compiler.CPUCompleteness.MulDiv
