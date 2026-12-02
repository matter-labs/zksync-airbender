module
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

inductive Mode where | xor | or | and
  deriving DecidableEq

def Mode.tag : Mode → Nat | .xor => 52 | .or => 53 | .and => 54

def Mode.operation : Mode → BitVec 8 → BitVec 8 → BitVec 8
  | .xor, a, b => a ^^^ b | .or, a, b => a ||| b | .and, a, b => a &&& b

structure Arguments where
  first : BitVec 32
  second : BitVec 32
  old : BitVec 32

def byte (value : BitVec 32) (i : Fin 4) : BitVec 8 := value.extractLsb' (8 * i.val) 8

def resultByte (mode : Mode) (args : Arguments) (i : Fin 4) : Nat :=
  (mode.operation (byte args.first i) (byte args.second i)).toNat

def low (mode : Mode) (args : Arguments) : Nat := resultByte mode args 0 + 256 * resultByte mode args 1
def high (mode : Mode) (args : Arguments) : Nat := resultByte mode args 2 + 256 * resultByte mode args 3

def output (mode : Mode) (args : Arguments) : BitVec 32 := BitVec.ofNat 32 (low mode args + 65536 * high mode args)

def raw {p : Nat} (mode : Mode) (args : Arguments) : Nat → ZMod p
  | 10 => mode.tag
  | 36 => (args.first.toNat % 65536 : Nat) | 37 => (args.first.toNat / 65536 : Nat)
  | 42 => (args.second.toNat % 65536 : Nat) | 43 => (args.second.toNat / 65536 : Nat)
  | 48 => (args.old.toNat % 65536 : Nat) | 49 => (args.old.toNat / 65536 : Nat)
  | 50 => low mode args | 51 => high mode args
  | 58 => resultByte mode args 0 | 62 => resultByte mode args 1
  | 66 => resultByte mode args 2 | 70 => resultByte mode args 3
  | 74 => (byte args.first 0).toNat | 75 => (byte args.first 2).toNat
  | 76 => (byte args.second 0).toNat | 77 => (byte args.second 2).toNat
  | _ => 0

def assignment (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  Bytes.materialize profile true (s.frame.apply (raw mode args))

end Airbender.UnifiedReduced.Standard.Construction.Binary
