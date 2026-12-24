module
public import Proven.UnifiedReduced.Standard.Construction.Binary.RowCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

abbrev Mode := Binary.Mode

structure Arguments where
  first : BitVec 32
  old : BitVec 32
  immediate : BitVec 32

def sign (args : Arguments) : Nat := if (args.immediate.toNat / 256 % 256) < 128 then 0 else 255

def immediateByte (args : Arguments) (i : Fin 4) : Nat :=
  if i.val = 0 then (args.immediate.toNat % 256) else
  if i.val = 1 then (args.immediate.toNat / 256 % 256) else sign args

def padded (args : Arguments) : BitVec 32 := BitVec.ofNat 32
  (immediateByte args 0 + 256 * immediateByte args 1 + 65536 * sign args + 16777216 * sign args)

def helperArguments (args : Arguments) : Binary.Arguments := ⟨args.first, padded args, args.old⟩

def raw {p : Nat} (mode : Mode) (args : Arguments) (i : Nat) : ZMod p :=
  match i with
  | 8 => immediateByte args 0 | 9 => immediateByte args 1 | 57 => sign args
  | 42 | 43 | 76 | 77 => 0
  | _ => Binary.raw mode (helperArguments args) i

def assignment (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  Bytes.materialize profile true (s.frame.apply (raw mode args))

end Airbender.UnifiedReduced.Standard.Construction.BinaryImmediate
