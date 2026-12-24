module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Natural
public import Proven.SubwordMemory.RVData
public import Proven.Arithmetic.Word

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def lowFlag (args : Arguments) : Bool := decide (lowBit args = 1)
def highFlag (args : Arguments) : Bool := decide (highBit args = 1)

theorem low_flag (args : Arguments) : (lowFlag args).toNat = lowBit args := by
  rcases (offset_bits args).1 with eq | eq <;> simp [lowFlag,eq]

theorem high_flag (args : Arguments) : (highFlag args).toNat = highBit args := by
  rcases (offset_bits args).2 with eq | eq <;> simp [highFlag,eq]

def half (args : Arguments) (word : BitVec 32) : Nat :=
  if highFlag args then word.toNat/65536 else word.toNat%65536

theorem half_bound (args : Arguments) (word : BitVec 32) : half args word < 65536 := by
  have bound := word.isLt
  unfold half
  split <;> omega

theorem old_half (args : Arguments) : half args args.old = oldHalf args := by
  simp [half,oldHalf,highFlag]

def readWord (rom : Nat → BitVec 32) (args : Arguments) : BitVec 32 :=
  if romBit args = 1 then rom (cell args/4) else args.second

def loadKey (mode : Mode) (args : Arguments) (word : BitVec 32) : Nat :=
  half args word+65536*mode.signed.toNat+131072*(lowFlag args).toNat

def loadData (mode : Mode) (rom : Nat → BitVec 32) (args : Arguments) : Word :=
  let data := Verification.subwordLoadLimbs mode.byte (loadKey mode args (readWord rom args))
  ⟨data.1,data.2⟩

def storeContribution (args : Arguments) : Nat := args.second.toNat%256*(if lowFlag args then 256 else 1)

def updatedHalf (mode : Mode) (args : Arguments) : Nat :=
  if mode.byte then clear args+storeContribution args else args.second.toNat%65536

def storeData (mode : Mode) (args : Arguments) : Word :=
  if highFlag args then ⟨args.old.toNat%65536,updatedHalf mode args⟩
  else ⟨updatedHalf mode args,args.old.toNat/65536⟩

def resultData (mode : Mode) (rom : Nat → BitVec 32) (args : Arguments) : Word :=
  if mode.store then storeData mode args else loadData mode rom args

def result (mode : Mode) (rom : Nat → BitVec 32) (args : Arguments) : BitVec 32 :=
  (resultData mode rom args).toBitVec

theorem flag_toNat (flag : Bool) : flag.toNat = (if flag then 1 else 0 : Nat) := by cases flag <;> rfl

theorem load_bound (mode : Mode) (rom : Nat → BitVec 32) (args : Arguments) : (loadData mode rom args).Bounded := by
  have extension := Verification.rv_subword_packed_extension mode.byte mode.signed (lowFlag args)
    (half args (readWord rom args)) (half_bound args _)
  simpa only [loadData,loadKey,flag_toNat] using extension.1

theorem updated_bound (mode : Mode) (args : Arguments) : updatedHalf mode args < 65536 := by
  have selected := half_bound args args.old
  rw [old_half] at selected
  have byte := Nat.mod_lt args.second.toNat (by decide : 0 < 256)
  have decomposition := Nat.mod_add_div (oldHalf args) 256
  have oldByte := Nat.mod_lt (oldHalf args) (by decide : 0 < 256)
  unfold updatedHalf storeContribution clear lowFlag
  split
  · split <;> simp_all <;> omega
  · exact Nat.mod_lt _ (by decide)

theorem store_bound (mode : Mode) (args : Arguments) : (storeData mode args).Bounded := by
  have small := updated_bound mode args
  have old := args.old.isLt
  unfold storeData Word.Bounded limbBase
  split <;> dsimp only <;> omega

theorem result_bound (mode : Mode) (rom : Nat → BitVec 32) (args : Arguments) : (resultData mode rom args).Bounded := by
  unfold resultData
  split
  · exact store_bound mode args
  · exact load_bound mode rom args

theorem result_limbs (mode : Mode) (rom : Nat → BitVec 32) (args : Arguments) :
    (result mode rom args).toNat%65536 = (resultData mode rom args).lo ∧
    (result mode rom args).toNat/65536 = (resultData mode rom args).hi := by
  have bounded := result_bound mode rom args
  have encoded := Word.toBitVec_toNat bounded
  dsimp only [result]
  dsimp only [Word.value,Word.Bounded,limbBase] at *
  constructor <;> omega

end Airbender.Compiler.CPUCompleteness.SubwordMemory
