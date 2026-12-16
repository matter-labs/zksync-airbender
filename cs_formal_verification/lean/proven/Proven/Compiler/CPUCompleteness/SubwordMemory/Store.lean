module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Fields

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def storeKey (args : Arguments) : Nat := args.second.toNat%65536+65536*lowBit args

def storeTuple (mode : Mode) (args : Arguments) : Vector Nat 9 :=
  if mode.byte then Verification.subwordDataRow (storeKey args) (storeContribution args) 0 29
  else Verification.subwordDataRow 0 0 0 0

theorem store_key_bound (args : Arguments) : storeKey args < 131072 := by
  have half := Nat.mod_lt args.second.toNat (by decide : 0 < 65536)
  have bit := (offset_bits args).1
  unfold storeKey
  omega

theorem store_packed (args : Arguments) : Verification.subwordStoreContribution false (storeKey args) = storeContribution args := by
  have selected := Nat.mod_lt args.second.toNat (by decide : 0 < 65536)
  have packed := Verification.subword_store_packed false (lowFlag args) (args.second.toNat%65536) selected
  have byte : (args.second.toNat%65536)%256 = args.second.toNat%256 := by omega
  simp only [← flag_toNat,low_flag,byte] at packed
  simpa [storeKey,storeContribution] using packed

theorem store_row (rom : Nat → BitVec 32) (mode : Mode) (args : Arguments) :
    ∃ index : Fin 13238273, storeTuple mode args = Verification.subwordRow rom index := by
  cases byte : mode.byte
  · exact ⟨0,by simpa only [storeTuple,byte,Bool.false_eq_true,ite_false] using zero_row rom⟩
  · obtain ⟨index,member⟩ := contribution_row rom false (storeKey args) (store_key_bound args)
    refine ⟨index,?_⟩
    rw [store_packed] at member
    simpa only [storeTuple,byte,Bool.false_eq_true,ite_false,ite_true] using member

theorem store_half (rom : Nat → BitVec 32) (mode : Mode) (args : Arguments) (store : mode.store = true) :
    half args (result mode rom args) = updatedHalf mode args := by
  have limbs := result_limbs mode rom args
  simp only [resultData,store,↓reduceIte] at limbs
  unfold half
  cases flag : highFlag args
  · rw [limbs.1]
    simp only [storeData,flag,Bool.false_eq_true,ite_false]
  · rw [limbs.2]
    simp only [storeData,flag,ite_true]

theorem store_low (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (store : mode.store = true) : assignment mode s args (result mode rom args) 55 =
      (if mode.byte then (storeContribution args : F) else 0) := by
  rw [assignment,materialize_data_low,primary_store,store]
  norm_num
  change (highBit args : F)*(((result mode rom args).toNat/65536 : Nat) : F)+
    (1-(highBit args : F))*(((result mode rom args).toNat%65536 : Nat) : F)-
    (mode.byte.toNat : F)*(clear args : F)-(1-(mode.byte.toNat : F))*((args.second.toNat%65536 : Nat) : F) = _
  rw [half_field,store_half rom mode args store]
  cases byte : mode.byte
  all_goals norm_num [updatedHalf,byte,Nat.cast_add]

theorem store_high (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (store : mode.store = true) : assignment mode s args (result mode rom args) 58 = 0 := by
  rw [assignment,materialize_data_high,primary_store,store]
  norm_num
  change (highBit args : F)*((((result mode rom args).toNat%65536 : Nat) : F)-((args.old.toNat%65536 : Nat) : F))+
    (1-(highBit args : F))*((((result mode rom args).toNat/65536 : Nat) : F)-((args.old.toNat/65536 : Nat) : F)) = 0
  have limbs := result_limbs mode rom args
  rw [limbs.1,limbs.2]
  simp only [resultData,store,↓reduceIte]
  rw [← high_flag args]
  cases flag : highFlag args
  all_goals norm_num [storeData,flag]

theorem store_key (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (store : mode.store = true) (ram : romBit args = 0) :
    assignment mode s args output 52 = (if mode.byte then (storeKey args : F) else 0) := by
  rw [assignment,materialize_key,primary_store,primary_rom,store,ram]
  cases byte : mode.byte
  all_goals norm_num [primary,byte,storeKey,Nat.cast_add,Nat.cast_mul]

theorem store_tag (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (store : mode.store = true) (ram : romBit args = 0) :
    assignment mode s args output 61 = (if mode.byte then 29 else 0) := by
  rw [assignment,materialize_tag,primary_store,primary_rom,store,ram]
  cases byte : mode.byte
  all_goals norm_num [primary,byte]

theorem store_query (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (conditions : Conditions mode args) (store : mode.store = true) :
    CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode rom args)) =
      (storeTuple mode args).toList.map (fun n : Nat => (n : F)) := by
  have ram := conditions.storeRam store
  rw [data_view,store_key mode s args _ store ram,store_low rom mode s args store,
    store_high rom mode s args store,store_tag mode s args _ store ram]
  cases byte : mode.byte <;> simp [storeTuple,byte,Verification.subwordDataRow]

theorem store_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (conditions : Conditions mode args) (store : mode.store = true) :
    ∃ index, CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program _ (store_row (ROM.wordsRV initial) mode args)
  exact ⟨index,(store_query (ROM.wordsRV initial) mode s args conditions store).trans member⟩

end Airbender.Compiler.CPUCompleteness.SubwordMemory
