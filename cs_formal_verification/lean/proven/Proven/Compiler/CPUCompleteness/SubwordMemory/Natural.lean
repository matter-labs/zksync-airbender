module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Model
public import Proven.UnifiedReduced.Standard.Construction.Control.Natural

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem address_bound (args : Arguments) : address args < 4294967296 := Nat.mod_lt _ (by decide)

theorem cell_bound (args : Arguments) : cell args < 4294967296 := by
  have small := address_bound args
  unfold cell
  omega

theorem cell_parts (args : Arguments) :
    cell args+lowBit args+2*highBit args = address args ∧
    cell args%65536+lowBit args+2*highBit args = address args%65536 ∧
    cell args/65536 = address args/65536 ∧ cell args%4 = 0 := by
  dsimp only [cell,lowBit,highBit]
  omega

theorem cell_quarters (args : Arguments) : cell args%65536 = 4*(cell args%65536/4) := by
  have aligned := (cell_parts args).2.2.2
  omega

def carryLow (args : Arguments) : Nat := (args.base.toNat%65536+args.immediate.toNat%65536)/65536
def carryHigh (args : Arguments) : Nat := (args.base.toNat+args.immediate.toNat)/4294967296

theorem address_limbs (args : Arguments) :
    args.base.toNat%65536+args.immediate.toNat%65536 =
      cell args%65536+lowBit args+2*highBit args+65536*carryLow args ∧
    args.base.toNat/65536+args.immediate.toNat/65536+carryLow args =
      cell args/65536+65536*carryHigh args := by
  have sum := Standard.Construction.Control.addition_limbs args.base.toNat args.immediate.toNat
  have parts := cell_parts args
  dsimp only [carryLow,carryHigh,address] at *
  constructor <;> omega

theorem carry_bits (args : Arguments) :
    (carryLow args = 0 ∨ carryLow args = 1) ∧ (carryHigh args = 0 ∨ carryHigh args = 1) :=
  Standard.Construction.Control.addition_bits _ _ args.base.isLt args.immediate.isLt

theorem offset_bits (args : Arguments) :
    (lowBit args = 0 ∨ lowBit args = 1) ∧ (highBit args = 0 ∨ highBit args = 1) := by
  dsimp only [lowBit,highBit]
  omega

theorem rom_bit (args : Arguments) : romBit args = 0 ∨ romBit args = 1 := by unfold romBit; split <;> simp

def regionCode (args : Arguments) : Nat := 65536*romBit args+cell args/65536-64

theorem region_sub (args : Arguments) : 64 ≤ 65536*romBit args+cell args/65536 := by
  unfold romBit
  split <;> omega

theorem region_bound (args : Arguments) : regionCode args < 65536 := by
  have small := cell_bound args
  unfold regionCode romBit
  split <;> omega

theorem region_field (args : Arguments) : (regionCode args : F) = (cell args/65536 : Nat)-64+65536*(romBit args : Nat) := by
  rw [regionCode,Nat.cast_sub (region_sub args)]
  push_cast
  ring

end Airbender.Compiler.CPUCompleteness.SubwordMemory
