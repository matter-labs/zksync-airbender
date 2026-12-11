module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Natural

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def lowCarryField (args : Arguments) : F := (-30720)*
  ((args.base.toNat%65536 : Nat)+(args.immediate.toNat%65536 : Nat)-(cell args%65536 : Nat)-
    (lowBit args : Nat)-2*(highBit args : Nat))

def highCarryField (args : Arguments) : F := (-30720)*
  (lowCarryField args+(args.base.toNat/65536 : Nat)+(args.immediate.toNat/65536 : Nat)-(cell args/65536 : Nat))

theorem lowCarryField_nat (args : Arguments) : lowCarryField args = (carryLow args : Nat) := by
  have limbs := congrArg (fun n : Nat => (n : F)) (address_limbs args).1
  push_cast at limbs
  have inverse : (-30720 : F)*65536 = 1 := by decide +kernel
  unfold lowCarryField
  linear_combination (-30720 : F)*limbs+(carryLow args : F)*inverse

theorem highCarryField_nat (args : Arguments) : highCarryField args = (carryHigh args : Nat) := by
  have limbs := congrArg (fun n : Nat => (n : F)) (address_limbs args).2
  push_cast at limbs
  have inverse : (-30720 : F)*65536 = 1 := by decide +kernel
  unfold highCarryField
  rw [lowCarryField_nat]
  linear_combination (-30720 : F)*limbs+(carryHigh args : F)*inverse

theorem cell_mux (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    let w := primary mode s args output
    ((1-w 10)*w 21+w 10*w 27 = (cell args%65536 : Nat)) ∧
    ((1-w 10)*w 22+w 10*w 28 = (cell args/65536 : Nat)) := by
  cases mode
  all_goals norm_num [primary,Mode.store]

theorem helper_low (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    assignment mode s args output 37 = lowCarryField args := by
  change (-30720)*(((args.base.toNat%65536 : Nat) : F)+((args.immediate.toNat%65536 : Nat) : F)-
    ((1-primary mode s args output 10)*primary mode s args output 21+
      primary mode s args output 10*primary mode s args output 27)-
    (lowBit args : F)-2*(highBit args : F)) = _
  rw [(cell_mux mode s args output).1]
  rfl

theorem helper_high (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    assignment mode s args output 38 = highCarryField args := by
  change (-30720)*(assignment mode s args output 37+((args.base.toNat/65536 : Nat) : F)+
    ((args.immediate.toNat/65536 : Nat) : F)-((1-primary mode s args output 10)*primary mode s args output 22+
      primary mode s args output 10*primary mode s args output 28)) = _
  rw [helper_low,(cell_mux mode s args output).2]
  rfl

theorem helper_cell (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    assignment mode s args output 39 = (cell args%65536 : Nat) :=
  (cell_mux mode s args output).1

theorem helper_region (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) :
    assignment mode s args output 42 = (regionCode args : Nat) := by
  change (1-primary mode s args output 10)*primary mode s args output 22+
    primary mode s args output 10*primary mode s args output 28-64+65536*(romBit args : F) = _
  rw [(cell_mux mode s args output).2]
  exact (region_field args).symm


structure Conditions (mode : Mode) (args : Arguments) : Prop where
  halfAligned : mode.byte = false → lowBit args = 0
  storeRam : mode.store = true → romBit args = 0

end Airbender.Compiler.CPUCompleteness.SubwordMemory
