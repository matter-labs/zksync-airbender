module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.SourceBridge
public import Proven.UnifiedReduced.Modular.FrameConstruction.Arithmetic
public import Human.Helpers.Tables.Subword

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

inductive Mode where
  | lb | lbu | lh | lhu | sb | sh
  deriving DecidableEq

def Mode.store : Mode → Bool | .sb | .sh => true | _ => false
def Mode.byte : Mode → Bool | .lb | .lbu | .sb => true | _ => false
def Mode.signed : Mode → Bool | .lb | .lh => true | _ => false

def Mode.mask (mode : Mode) : Nat := mode.store.toNat+2*mode.byte.toNat+4*mode.signed.toNat

def Mode.instruction (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : RV.Instr :=
  match mode with
  | .lb => .load 1 true rd rs1 offset | .lbu => .load 1 false rd rs1 offset
  | .lh => .load 2 true rd rs1 offset | .lhu => .load 2 false rd rs1 offset
  | .sb => .store 1 rs2 rs1 offset | .sh => .store 2 rs2 rs1 offset

structure Arguments where
  base : BitVec 32
  immediate : BitVec 32
  second : BitVec 32
  old : BitVec 32

def address (args : Arguments) : Nat := (args.base.toNat+args.immediate.toNat)%4294967296
def cell (args : Arguments) : Nat := address args-address args%4
def lowBit (args : Arguments) : Nat := address args%2
def highBit (args : Arguments) : Nat := address args/2%2
def romBit (args : Arguments) : Nat := if cell args/65536 < 64 then 1 else 0

def oldHalf (args : Arguments) : Nat := if highBit args = 1 then args.old.toNat/65536 else args.old.toNat%65536

def clear (args : Arguments) : Nat := if lowBit args = 1 then oldHalf args%256 else oldHalf args-oldHalf args%256

/-- Primary row data are architectural words and the staged memory frame.
    The actual captured definitions are materialized separately. -/
def primary (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) : Nat → F
  | 0 => s.frame.pc.1 | 1 => s.frame.pc.2
  | 2 => s.frame.clock.1 | 3 => s.frame.clock.2
  | 4 => 1 | 5 => s.frame.rs1 | 6 => s.frame.rs2 | 7 => s.frame.rd
  | 8 => (args.immediate.toNat%65536 : Nat) | 9 => (args.immediate.toNat/65536 : Nat)
  | 10 => mode.store.toNat | 11 => mode.byte.toNat | 12 => mode.signed.toNat
  | 13 => s.frame.nextPC.1 | 14 => s.frame.nextPC.2
  | 15 => s.frame.nextClock.1 | 16 => s.frame.nextClock.2
  | 17 => (s.frame.previous 0).1 | 18 => (s.frame.previous 0).2
  | 19 => (args.base.toNat%65536 : Nat) | 20 => (args.base.toNat/65536 : Nat)
  | 21 => if mode.store then s.frame.rs2 else (cell args%65536 : Nat)
  | 22 => if mode.store then 0 else (cell args/65536 : Nat)
  | 23 => (s.frame.previous 1).1 | 24 => (s.frame.previous 1).2
  | 25 => (args.second.toNat%65536 : Nat) | 26 => (args.second.toNat/65536 : Nat)
  | 27 => if mode.store then (cell args%65536 : Nat) else s.frame.rd
  | 28 => if mode.store then (cell args/65536 : Nat) else 0
  | 29 => (s.frame.previous 2).1 | 30 => (s.frame.previous 2).2
  | 31 => (args.old.toNat%65536 : Nat) | 32 => (args.old.toNat/65536 : Nat)
  | 33 => (output.toNat%65536 : Nat) | 34 => (output.toNat/65536 : Nat)
  | 35 => lowBit args | 36 => highBit args
  | 40 => (cell args%65536/4 : Nat) | 41 => romBit args | 43 => clear args
  | 62 => s.frame.borrows 0 | 63 => s.frame.borrows 1 | 64 => s.frame.borrows 2
  | _ => 0

/-- Each Define row is evaluated by a total expression over primary inputs. -/
def materialize (w : Nat → F) : Nat → F :=
  let store := w 10
  let byte := w 11
  let signed := w 12
  let b0 := w 35
  let b1 := w 36
  let rom := w 41
  let ram := 1-store-rom
  let cellLow := (1-store)*w 21+store*w 27
  let cellHigh := (1-store)*w 22+store*w 28
  let carryLow := (-30720)*(w 19+w 8-cellLow-b0-2*b1)
  let carryHigh := (-30720)*(carryLow+w 20+w 9-cellHigh)
  let oldH := b1*w 32+(1-b1)*w 31
  let readH := b1*w 26+(1-b1)*w 25
  let newH := b1*w 34+(1-b1)*w 33
  let rawKey := cellLow+65536*cellHigh+4194304*signed+8388608*b1+16777216*b0
  let readKey := readH+65536*signed+131072*b0
  let storeKey := byte*(w 25+65536*b0)
  let key := rom*rawKey+ram*readKey+store*storeKey
  let contribution := newH-byte*w 43-(1-byte)*w 25
  let opposite := b1*(w 33-w 31)+(1-b1)*(w 34-w 32)
  let tag := rom*((1-byte)*44+byte*45)+ram*((1-byte)*42+byte*43)+store*byte*29
  fun i => match i with
  | 37 => carryLow | 38 => carryHigh | 39 => cellLow | 42 => cellHigh-64+65536*rom
  | 44 => oldH+65536*b0 | 45 => w 43 | 46 => rom | 47 => ram | 48 => store
  | 49 => rawKey | 50 => readKey | 51 => storeKey | 52 => key | 53 => w 33
  | 54 => contribution | 55 => (rom+ram)*w 33+store*contribution
  | 56 => w 34 | 57 => opposite | 58 => (rom+ram)*w 34+store*opposite
  | 59 => tag | 60 => w 4 | 61 => w 4*tag
  | _ => w i

def assignment (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (output : BitVec 32) : Nat → F :=
  materialize (primary mode s args output)

end Airbender.Compiler.CPUCompleteness.SubwordMemory
