module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Tables

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def halfValue (word : BitVec 32) (high : Bool) : Nat :=
  if high then word.toNat/65536 else word.toNat%65536

def romTuple (rom : Nat → BitVec 32) (address : Nat) (byte signed highHalf highByte : Bool) : Vector Nat 9 :=
  let half := halfValue (rom (address/4)) highHalf
  let data := Verification.subwordLoadLimbs byte (half+65536*signed.toNat+131072*highByte.toNat)
  Verification.subwordDataRow (address+4194304*signed.toNat+8388608*highHalf.toNat+
    (if byte then 16777216*highByte.toNat else 0)) data.1 data.2 (if byte then 45 else 44)

theorem rom_half_row (rom : Nat → BitVec 32) (address : Nat) (signed highHalf : Bool)
    (aligned : address%4 = 0) (small : address < 4194304) :
    ∃ index : Fin 13238273, romTuple rom address false signed highHalf false = Verification.subwordRow rom index := by
  let key := 4*(address/4)+2*signed.toNat+highHalf.toNat
  have keyBound : key < 4194304 := by cases signed <;> cases highHalf <;> dsimp [key] <;> omega
  have digits : key/4 = address/4 ∧ key/2%2 = signed.toNat ∧ key%2 = highHalf.toNat := by
    cases signed <;> cases highHalf <;> dsimp [key] <;> omega
  have addressEq : 4*(address/4) = address := by omega
  have highBound : (rom (address/4)).toNat/65536 < 65536 := by have bound := (rom (address/4)).isLt; omega
  refine ⟨⟨655361+key,by omega⟩,?_⟩
  conv_rhs =>
    dsimp only [Verification.subwordRow]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left,digits.1,digits.2.1,digits.2.2,addressEq]
  cases signed <;> cases highHalf
  all_goals simp [romTuple,halfValue,Nat.mod_eq_of_lt highBound]

theorem rom_byte_row (rom : Nat → BitVec 32) (address : Nat) (signed highHalf highByte : Bool)
    (aligned : address%4 = 0) (small : address < 4194304) :
    ∃ index : Fin 13238273, romTuple rom address true signed highHalf highByte = Verification.subwordRow rom index := by
  let key := 8*(address/4)+4*signed.toNat+2*highHalf.toNat+highByte.toNat
  have keyBound : key < 8388608 := by cases signed <;> cases highHalf <;> cases highByte <;> dsimp [key] <;> omega
  have digits : key/8 = address/4 ∧ key/4%2 = signed.toNat ∧ key/2%2 = highHalf.toNat ∧ key%2 = highByte.toNat := by
    cases signed <;> cases highHalf <;> cases highByte <;> dsimp [key] <;> omega
  have addressEq : 4*(address/4) = address := by omega
  have highBound : (rom (address/4)).toNat/65536 < 65536 := by have bound := (rom (address/4)).isLt; omega
  refine ⟨⟨4849665+key,by omega⟩,?_⟩
  conv_rhs =>
    dsimp only [Verification.subwordRow]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left,digits.1,digits.2.1,digits.2.2.1,digits.2.2.2,addressEq]
  cases signed <;> cases highHalf <;> cases highByte
  all_goals simp [romTuple,halfValue,Nat.mod_eq_of_lt highBound]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
