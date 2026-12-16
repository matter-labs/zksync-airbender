module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Certificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Modular.FrameConstruction
set_option warningAsError true

structure Arguments where
  first : BitVec 32
  second : BitVec 32
  old : BitVec 32
  immediate : BitVec 32

def address (args : Arguments) : Nat := (args.first.toNat + args.immediate.toNat) % 4294967296

def romBit (profile : Profile) (args : Arguments) : Nat := if address args / 65536 < profile.romLimbs then 1 else 0

def output (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (args : Arguments) : BitVec 32 :=
  if store then args.second else if romBit profile args = 1 then rom (address args / 4) else args.second

def raw (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (args : Arguments) : Nat → ZMod profile.modulus
  | 8 => (args.immediate.toNat % 65536 : Nat) | 9 => (args.immediate.toNat / 65536 : Nat)
  | 36 => (args.first.toNat % 65536 : Nat) | 37 => (args.first.toNat / 65536 : Nat)
  | 42 => (args.second.toNat % 65536 : Nat) | 43 => (args.second.toNat / 65536 : Nat)
  | 48 => (args.old.toNat % 65536 : Nat) | 49 => (args.old.toNat / 65536 : Nat)
  | 50 => ((output profile store rom args).toNat % 65536 : Nat)
  | 51 => ((output profile store rom args).toNat / 65536 : Nat)
  | 52 => ((args.first.toNat % 65536 + args.immediate.toNat % 65536) / 65536 : Nat)
  | 53 => ((args.first.toNat + args.immediate.toNat) / 4294967296 : Nat)
  | 54 => romBit profile args
  | 57 => (address args % 65536 : Nat) | 58 => (address args / 65536 : Nat)
  | 74 => (address args % 65536 / 4 : Nat)
  | _ => 0

def assignment (profile : Profile) (store : Bool) (rom : Nat → BitVec 32) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  materialize profile store (s.frame.apply (raw profile store rom args))

end Airbender.UnifiedReduced.Standard.Construction.Memory
