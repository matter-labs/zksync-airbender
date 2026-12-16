module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Certificate
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

inductive Mode where | slt | sltu | slti | sltiu
  deriving DecidableEq

def Mode.immediate : Mode → Bool | .slti | .sltiu => true | _ => false
def Mode.tag : Mode → Nat | .slt | .slti => 2 | .sltu | .sltiu => 3

structure Arguments where
  first : BitVec 32
  second : BitVec 32
  old : BitVec 32
  immediate : BitVec 32

def readSecond (mode : Mode) (args : Arguments) : BitVec 32 := if mode.immediate then 0 else args.second
def readImmediate (mode : Mode) (args : Arguments) : BitVec 32 := if mode.immediate then args.immediate else 0
def right (mode : Mode) (args : Arguments) : BitVec 32 := if mode.immediate then args.immediate else args.second

def difference (mode : Mode) (args : Arguments) : Nat := Arithmetic.subOutput args.first.toNat (right mode args).toNat

def zeroBit (mode : Mode) (args : Arguments) : Nat :=
  if difference mode args % 65536 + difference mode args / 65536 = 0 then 1 else 0

def signFirst (args : Arguments) : Nat := args.first.toNat / 65536 / 32768
def signRight (mode : Mode) (args : Arguments) : Nat := (right mode args).toNat / 65536 / 32768

def key (mode : Mode) (args : Arguments) : Nat :=
  signRight mode args + 2 * signFirst args +
    4 * Arithmetic.borrowHigh args.first.toNat (right mode args).toNat + 8 * zeroBit mode args + 16 * mode.tag

def result (mode : Mode) (args : Arguments) : Nat := Verification.conditionalValue (Setup.conditionalKey (key mode args))

def output (mode : Mode) (args : Arguments) : BitVec 32 := BitVec.ofNat 32 (result mode args)

def cleanLow (s : Parameters) : Nat := (s.pc + 4) % 65536 - (s.pc + 4) % 65536 % 4

def cleanFrame {p : Nat} (s : Parameters) : Frame (ZMod p) :=
  {s.frame with nextPC := ((cleanLow s : Nat), ((s.pc + 4) / 65536 : Nat))}

def raw {p : Nat} (mode : Mode) (s : Parameters) (args : Arguments) : Nat → ZMod p
  | 8 => ((readImmediate mode args).toNat % 65536 : Nat)
  | 9 => ((readImmediate mode args).toNat / 65536 : Nat)
  | 10 => mode.tag
  | 36 => (args.first.toNat % 65536 : Nat) | 37 => (args.first.toNat / 65536 : Nat)
  | 42 => ((readSecond mode args).toNat % 65536 : Nat) | 43 => ((readSecond mode args).toNat / 65536 : Nat)
  | 48 => (args.old.toNat % 65536 : Nat) | 49 => (args.old.toNat / 65536 : Nat)
  | 52 => (Arithmetic.borrowLow args.first.toNat (right mode args).toNat : Nat)
  | 53 => (Arithmetic.borrowHigh args.first.toNat (right mode args).toNat : Nat)
  | 54 => (carry 65536 s.pc : Nat)
  | 56 => ((s.pc + 4) % 65536 / 2 % 2 : Nat)
  | 57 => zeroBit mode args | 58 => signFirst args | 59 => result mode args | 61 => signRight mode args
  | 64 => ((s.pc + 4) % 65536 : Nat)
  | 74 => (difference mode args % 65536 : Nat) | 75 => (difference mode args / 65536 : Nat)
  | _ => 0

def assignment (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  materialize profile ((cleanFrame s).apply (raw mode s args))

end Airbender.UnifiedReduced.Standard.Construction.Comparison
