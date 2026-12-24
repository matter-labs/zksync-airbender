module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Views
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Tables

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem half_field (args : Arguments) (word : BitVec 32) :
    (highBit args : F)*((word.toNat/65536 : Nat) : F)+(1-(highBit args : F))*((word.toNat%65536 : Nat) : F) =
      (half args word : Nat) := by
  rcases (offset_bits args).2 with bit | bit <;> simp [half,highFlag,bit]

def clearKey (args : Arguments) : Nat := oldHalf args+65536*lowBit args

theorem clear_key_bound (args : Arguments) : clearKey args < 131072 := by
  have selected := half_bound args args.old
  rw [old_half] at selected
  have bit := (offset_bits args).1
  unfold clearKey
  omega

theorem clear_packed (args : Arguments) : Verification.subwordStoreContribution true (clearKey args) = clear args := by
  have selected := half_bound args args.old
  rw [old_half] at selected
  have packed := Verification.subword_store_packed true (lowFlag args) (oldHalf args) selected
  simp only [← flag_toNat,low_flag] at packed
  simpa [clearKey,clear,lowFlag] using packed

theorem clear_row (rom : Nat → BitVec 32) (args : Arguments) :
    ∃ index : Fin 13238273, Verification.subwordDataRow (clearKey args) (clear args) 0 30 =
      Verification.subwordRow rom index := by
  obtain ⟨index,member⟩ := contribution_row rom true (clearKey args) (clear_key_bound args)
  refine ⟨index,?_⟩
  rw [clear_packed] at member
  exact member

theorem clear_query (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    CPUWitnesses.SubwordMemory.sourceFields14 (assignment mode s args output) =
      (Verification.subwordDataRow (clearKey args) (clear args) 0 30).toList.map (fun n : Nat => (n : F)) := by
  rw [clear_view]
  have selected := half_field args args.old
  rw [old_half] at selected
  have first : assignment mode s args output 44 = (clearKey args : Nat) := by
    change (highBit args : F)*((args.old.toNat/65536 : Nat) : F)+
      (1-(highBit args : F))*((args.old.toNat%65536 : Nat) : F)+65536*(lowBit args : F) = _
    rw [selected]
    simp only [clearKey,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [first]
  rfl

theorem clear_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    ∃ index, CPUWitnesses.SubwordMemory.sourceFields14 (assignment mode s args output) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program _ (clear_row (ROM.wordsRV initial) args)
  exact ⟨index,(clear_query mode s args output).trans member⟩

end Airbender.Compiler.CPUCompleteness.SubwordMemory
