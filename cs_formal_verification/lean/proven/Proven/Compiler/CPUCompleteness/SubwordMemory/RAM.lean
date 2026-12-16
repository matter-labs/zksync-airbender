module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Fields

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def ramTuple (mode : Mode) (args : Arguments) : Vector Nat 9 :=
  let key := loadKey mode args args.second
  let data := Verification.subwordLoadLimbs mode.byte key
  Verification.subwordDataRow key data.1 data.2 (if mode.byte then 43 else 42)

theorem ram_key_bound (mode : Mode) (args : Arguments) (conditions : Conditions mode args) :
    loadKey mode args args.second < if mode.byte then 262144 else 131072 := by
  have half := half_bound args args.second
  have signed : mode.signed.toNat = 0 ∨ mode.signed.toNat = 1 := by cases mode.signed <;> simp
  have bit := (offset_bits args).1
  unfold loadKey
  rw [low_flag]
  cases byte : mode.byte
  · have aligned := conditions.halfAligned byte
    simp only [Bool.false_eq_true,ite_false]
    omega
  · simp only [ite_true]
    omega

theorem ram_row (rom : Nat → BitVec 32) (mode : Mode) (args : Arguments) (conditions : Conditions mode args) :
    ∃ index : Fin 13238273, ramTuple mode args = Verification.subwordRow rom index :=
  load_row rom mode.byte _ (ram_key_bound mode args conditions)

theorem ram_query (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (load : mode.store = false) (ram : romBit args = 0) :
    CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode rom args)) =
      (ramTuple mode args).toList.map (fun n : Nat => (n : F)) := by
  rw [data_view,ram_key mode s args _ load ram,load_low mode s args _ load,
    load_high mode s args _ load,ram_tag mode s args _ load ram]
  have limbs := result_limbs mode rom args
  simp only [resultData,load,Bool.false_eq_true,ite_false,loadData,readWord,ram,Nat.zero_ne_one] at limbs
  rw [limbs.1,limbs.2]
  rfl

theorem ram_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (conditions : Conditions mode args) (load : mode.store = false) (ram : romBit args = 0) :
    ∃ index, CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program _ (ram_row (ROM.wordsRV initial) mode args conditions)
  exact ⟨index,(ram_query (ROM.wordsRV initial) mode s args load ram).trans member⟩

end Airbender.Compiler.CPUCompleteness.SubwordMemory
