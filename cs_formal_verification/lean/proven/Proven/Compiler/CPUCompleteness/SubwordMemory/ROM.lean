module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.RAM
public import Proven.Compiler.CPUCompleteness.SubwordMemory.ROMTables

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def romKey (mode : Mode) (args : Arguments) : Nat :=
  cell args+4194304*mode.signed.toNat+8388608*highBit args+16777216*lowBit args

theorem rom_key (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (load : mode.store = false) (rom : romBit args = 1) :
    assignment mode s args output 52 = ((romKey mode args : Nat) : F) := by
  have low := (cell_mux mode s args output).1
  have high := (cell_mux mode s args output).2
  rw [primary_store,load] at low high
  norm_num at low high
  rw [assignment,materialize_key,primary_store,primary_rom,load,rom]
  norm_num
  rw [low,high]
  change ((cell args%65536 : Nat) : F)+65536*((cell args/65536 : Nat) : F)+
    4194304*(mode.signed.toNat : F)+8388608*(highBit args : F)+16777216*(lowBit args : F) = _
  have parts := congrArg (fun n : Nat => (n : F)) (Nat.mod_add_div (cell args) 65536)
  push_cast at parts
  simp only [romKey,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination parts

theorem rom_tag (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (load : mode.store = false) (rom : romBit args = 1) :
    assignment mode s args output 61 = ((if mode.byte then 45 else 44 : Nat) : F) := by
  rw [assignment,materialize_tag,primary_store,primary_rom,load,rom]
  cases byte : mode.byte
  all_goals norm_num [primary,byte]

theorem rom_key_tuple (mode : Mode) (args : Arguments) (conditions : Conditions mode args) :
    romKey mode args = cell args+4194304*mode.signed.toNat+8388608*(highFlag args).toNat+
      (if mode.byte then 16777216*(lowFlag args).toNat else 0) := by
  unfold romKey
  rw [← high_flag args,← low_flag args]
  cases byte : mode.byte
  · have aligned := conditions.halfAligned byte
    simp [lowFlag,aligned]
  · rfl

theorem rom_row (rom : Nat → BitVec 32) (mode : Mode) (args : Arguments) (conditions : Conditions mode args)
    (inside : romBit args = 1) :
    ∃ index : Fin 13238273, romTuple rom (cell args) mode.byte mode.signed (highFlag args) (lowFlag args) =
      Verification.subwordRow rom index := by
  have small : cell args < 4194304 := by
    by_contra outside
    have high : ¬cell args/65536 < 64 := by omega
    simp [romBit,high] at inside
  have aligned := (cell_parts args).2.2.2
  cases byte : mode.byte
  · have zero := conditions.halfAligned byte
    have flag : lowFlag args = false := by simp [lowFlag,zero]
    rw [flag]
    exact rom_half_row rom _ _ _ aligned small
  · exact rom_byte_row rom _ _ _ _ aligned small

theorem rom_query (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (conditions : Conditions mode args) (load : mode.store = false) (inside : romBit args = 1) :
    CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode rom args)) =
      (romTuple rom (cell args) mode.byte mode.signed (highFlag args) (lowFlag args)).toList.map (fun n : Nat => (n : F)) := by
  rw [data_view,rom_key mode s args _ load inside,load_low mode s args _ load,
    load_high mode s args _ load,rom_tag mode s args _ load inside]
  have limbs := result_limbs mode rom args
  simp only [resultData,load,Bool.false_eq_true,ite_false,loadData,readWord,inside,ite_true] at limbs
  rw [limbs.1,limbs.2,rom_key_tuple mode args conditions]
  rfl

theorem rom_member (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (conditions : Conditions mode args) (load : mode.store = false) (inside : romBit args = 1) :
    ∃ index, CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index := by
  obtain ⟨index,member⟩ := fixed_member initial program _ (rom_row (ROM.wordsRV initial) mode args conditions inside)
  exact ⟨index,(rom_query (ROM.wordsRV initial) mode s args conditions load inside).trans member⟩

end Airbender.Compiler.CPUCompleteness.SubwordMemory
