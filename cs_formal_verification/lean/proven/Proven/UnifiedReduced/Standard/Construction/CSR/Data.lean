module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Certificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Modular.FrameConstruction
set_option warningAsError true

structure Arguments where
  old : BitVec 32
  response : BitVec 32

def raw {p : Nat} (args : Arguments) : Nat → ZMod p
  | 48 => (args.old.toNat % 65536 : Nat) | 49 => (args.old.toNat / 65536 : Nat)
  | 50 => (args.response.toNat % 65536 : Nat) | 51 => (args.response.toNat / 65536 : Nat)
  | _ => 0

def assignment (profile : Profile) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  materialize profile (s.frame.apply (raw args))

end Airbender.UnifiedReduced.Standard.Construction.CSR
