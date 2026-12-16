module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Clear
public import Proven.Compiler.CPUCompleteness.SubwordMemory.AddressField

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem materialize_key (w : Nat → F) : materialize w 52 =
    w 41*((1-w 10)*w 21+w 10*w 27+65536*((1-w 10)*w 22+w 10*w 28)+
      4194304*w 12+8388608*w 36+16777216*w 35)+
    (1-w 10-w 41)*(w 36*w 26+(1-w 36)*w 25+65536*w 12+131072*w 35)+
    w 10*(w 11*(w 25+65536*w 35)) := rfl

theorem materialize_data_low_raw (w : Nat → F) : materialize w 55 =
    (w 41+(1-w 10-w 41))*w 33+w 10*(w 36*w 34+(1-w 36)*w 33-w 11*w 43-(1-w 11)*w 25) := rfl

theorem materialize_data_high_raw (w : Nat → F) : materialize w 58 =
    (w 41+(1-w 10-w 41))*w 34+w 10*(w 36*(w 33-w 31)+(1-w 36)*(w 34-w 32)) := rfl

theorem materialize_data_low (w : Nat → F) : materialize w 55 =
    (1-w 10)*w 33+w 10*(w 36*w 34+(1-w 36)*w 33-w 11*w 43-(1-w 11)*w 25) := by
  rw [materialize_data_low_raw]
  ring

theorem materialize_data_high (w : Nat → F) : materialize w 58 =
    (1-w 10)*w 34+w 10*(w 36*(w 33-w 31)+(1-w 36)*(w 34-w 32)) := by
  rw [materialize_data_high_raw]
  ring

theorem materialize_tag (w : Nat → F) : materialize w 61 =
    w 4*(w 41*((1-w 11)*44+w 11*45)+(1-w 10-w 41)*((1-w 11)*42+w 11*43)+w 10*w 11*29) := rfl

theorem primary_store (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    primary mode s args output 10 = (mode.store.toNat : F) := rfl

theorem primary_rom (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    primary mode s args output 41 = (romBit args : F) := rfl

theorem load_low (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (load : mode.store = false) : assignment mode s args output 55 = ((output.toNat%65536 : Nat) : F) := by
  rw [assignment,materialize_data_low,primary_store,load]
  norm_num
  rfl

theorem load_high (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (load : mode.store = false) : assignment mode s args output 58 = ((output.toNat/65536 : Nat) : F) := by
  rw [assignment,materialize_data_high,primary_store,load]
  norm_num
  rfl

theorem ram_key (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (load : mode.store = false) (ram : romBit args = 0) :
    assignment mode s args output 52 = ((loadKey mode args args.second : Nat) : F) := by
  rw [assignment,materialize_key,primary_store,primary_rom,load,ram]
  norm_num
  change (highBit args : F)*((args.second.toNat/65536 : Nat) : F)+
    (1-(highBit args : F))*((args.second.toNat%65536 : Nat) : F)+65536*(mode.signed.toNat : F)+131072*(lowBit args : F) = _
  rw [half_field]
  simp only [loadKey,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,low_flag]

theorem ram_tag (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32)
    (load : mode.store = false) (ram : romBit args = 0) :
    assignment mode s args output 61 = ((if mode.byte then 43 else 42 : Nat) : F) := by
  rw [assignment,materialize_tag,primary_store,primary_rom,load,ram]
  cases byte : mode.byte
  all_goals norm_num [primary,byte]

end Airbender.Compiler.CPUCompleteness.SubwordMemory
