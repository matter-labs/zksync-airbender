module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.RowCertificate
public import Proven.ShiftBinop.Arithmetic

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Shift
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

inductive Mode where | sll | srl | sra | slli | srli | srai | rev8
  deriving DecidableEq

def Mode.tag : Mode → Nat
  | .sll | .slli => 1 | .srl | .srli => 2 | .sra | .srai => 3 | .rev8 => 5

def Mode.readsSecond : Mode → Bool | .sll | .srl | .sra => true | _ => false
def Mode.immediate : Mode → Bool | .slli | .srli | .srai => true | _ => false

structure Arguments where
  first : BitVec 32
  second : BitVec 32
  old : BitVec 32
  immediate : Fin 32

def readSecond (mode : Mode) (args : Arguments) : BitVec 32 := if mode.readsSecond then args.second else 0

def helperArguments (mode : Mode) (args : Arguments) : Binary.Arguments := ⟨args.first, readSecond mode args, args.old⟩
def helper (mode : Mode) (args : Arguments) : Nat := (Binary.byte (readSecond mode args) 0).toNat % 32

def immediate (mode : Mode) (args : Arguments) : Nat := if mode.immediate then args.immediate.val else 0

def amount (mode : Mode) (args : Arguments) : Nat := helper mode args + immediate mode args

def output (mode : Mode) (args : Arguments) : BitVec 32 := Verification.shiftOperation mode.tag args.first (amount mode args)

def contribution (mode : Mode) (args : Arguments) (i : Fin 4) : BitVec 32 :=
  Verification.shiftByteContribution i.val (Binary.byte args.first i).toNat (amount mode args) mode.tag

def part (mode : Mode) (args : Arguments) (i j : Fin 4) : Nat :=
  ((contribution mode args i).extractLsb' (8 * j.val) 8).toNat

def raw {p : Nat} (mode : Mode) (args : Arguments) (i : Nat) : ZMod p :=
  if h : 58 ≤ i ∧ i < 74 then
    (part mode args ⟨(i - 58) / 4, by omega⟩ ⟨(i - 58) % 4, Nat.mod_lt _ (by decide)⟩ : Nat)
  else match i with
  | 8 => immediate mode args | 10 => mode.tag | 57 => helper mode args
  | 50 => ((output mode args).toNat % 65536 : Nat)
  | 51 => ((output mode args).toNat / 65536 : Nat)
  | _ => Binary.raw .xor (helperArguments mode args) i

def assignment (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  Bytes.materialize profile false (s.frame.apply (raw mode args))

end Airbender.UnifiedReduced.Standard.Construction.Shift
