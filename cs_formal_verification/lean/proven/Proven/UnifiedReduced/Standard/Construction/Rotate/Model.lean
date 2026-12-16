module
public import Proven.UnifiedReduced.Standard.Construction.Binary.RowCertificate
public import Proven.Arithmetic.WordRotation

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

abbrev Arguments := Binary.Arguments

def amount (kind : Fin 4) : Nat := #[16,12,8,7][kind.val]!
def mop (kind : Fin 4) : BitVec 5 := (![16,12,8,7] : Fin 4 → BitVec 5) kind

def output (kind : Fin 4) (args : Arguments) : BitVec 32 := (args.first ^^^ args.second).rotateRight (amount kind)

def part (kind : Fin 4) (args : Arguments) (i j : Fin 4) : Nat :=
  ((Airbender.Arithmetic.rotatedByte32 (args.first ^^^ args.second) kind i).extractLsb' (8 * j.val) 8).toNat

def raw {p : Nat} (kind : Fin 4) (args : Arguments) (i : Nat) : ZMod p :=
  if h : 58 ≤ i ∧ i < 74 then
    (part kind args ⟨(i - 58) / 4, by omega⟩ ⟨(i - 58) % 4, Nat.mod_lt _ (by decide)⟩ : Nat)
  else match i with
  | 10 => (47 + kind.val : Nat)
  | 50 => ((output kind args).toNat % 65536 : Nat)
  | 51 => ((output kind args).toNat / 65536 : Nat)
  | _ => Binary.raw .xor args i

def assignment (profile : Profile) (kind : Fin 4) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  Bytes.materialize profile true (s.frame.apply (raw kind args))

end Airbender.UnifiedReduced.Standard.Construction.Rotate
