module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Columns

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem start_boundary (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) :
    (⟨.subwordMemory,assignment mode (parameters mode before time history rd rs1 rs2 offset)
      (stateArguments mode before rd rs1 rs2 offset) output⟩ : Row babyBearModulus PooledFamily).start =
      PCState.boundary before.pc (clock time) := rfl

theorem finish_boundary (mode : Mode) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (rd rs1 rs2 : RV.Reg) (offset output : BitVec 32) (pcFits : before.pc.toNat+4 < 4294967296) :
    (⟨.subwordMemory,assignment mode (parameters mode before time history rd rs1 rs2 offset)
      (stateArguments mode before rd rs1 rs2 offset) output⟩ : Row babyBearModulus PooledFamily).finish =
      PCState.boundary (before.pc+4) (clock (time+4)) := by
  have value : (before.pc+4).toNat = before.pc.toNat+4 := by
    rw [BitVec.toNat_add]
    change (before.pc.toNat+4)%4294967296 = _
    exact Nat.mod_eq_of_lt pcFits
  change (⟨(((before.pc.toNat+4)%65536 : Nat),((before.pc.toNat+4)/65536 : Nat)),clock (time+4)⟩ : PCState.State babyBearModulus) = _
  simp only [PCState.boundary,PCState.encode,Arithmetic.limbBase,value]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
