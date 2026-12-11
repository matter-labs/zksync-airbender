module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Result
public import Proven.Compiler.CPUCompleteness.Common.PublicTables

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem fixed_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (tuple : Vector Nat 9) (found : ∃ index : Fin 13238273, tuple = Verification.subwordRow (ROM.wordsRV initial) index) :
    ∃ index, tuple.toList.map (fun n : Nat => (n : F)) = NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index := by
  obtain ⟨index,eq⟩ := found
  obtain ⟨nativeIndex,member⟩ := Common.fixed_member initial program (.pooled .subwordMemory) index
  refine ⟨nativeIndex,?_⟩
  have reduced : Fin.ofNat 13238273 index.val = index := by apply Fin.ext; exact Nat.mod_eq_of_lt index.isLt
  simpa only [NativePublicSetup.fixedRow,reduced,eq] using member

theorem contribution_row (rom : Nat → BitVec 32) (clear : Bool) (key : Nat) (bound : key < 131072) :
    ∃ index : Fin 13238273,
      Verification.subwordDataRow key (Verification.subwordStoreContribution clear key) 0 (if clear then 30 else 29) =
        Verification.subwordRow rom index := by
  cases clear
  all_goals simp only [Bool.false_eq_true,ite_false,ite_true]
  · refine ⟨⟨1+key,by omega⟩,?_⟩
    dsimp only [Verification.subwordRow]
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]
  · refine ⟨⟨131073+key,by omega⟩,?_⟩
    dsimp only [Verification.subwordRow]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]

theorem load_row (rom : Nat → BitVec 32) (byte : Bool) (key : Nat)
    (bound : key < if byte then 262144 else 131072) :
    ∃ index : Fin 13238273,
      Verification.subwordDataRow key (Verification.subwordLoadLimbs byte key).1
        (Verification.subwordLoadLimbs byte key).2 (if byte then 43 else 42) = Verification.subwordRow rom index := by
  cases byte
  all_goals simp only [Bool.false_eq_true,ite_false,ite_true] at bound ⊢
  · refine ⟨⟨262145+key,by omega⟩,?_⟩
    dsimp only [Verification.subwordRow]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]
  · refine ⟨⟨393217+key,by omega⟩,?_⟩
    dsimp only [Verification.subwordRow]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel_left]

theorem zero_row (rom : Nat → BitVec 32) :
    Verification.subwordDataRow 0 0 0 0 = Verification.subwordRow rom 0 := rfl

end Airbender.Compiler.CPUCompleteness.SubwordMemory
