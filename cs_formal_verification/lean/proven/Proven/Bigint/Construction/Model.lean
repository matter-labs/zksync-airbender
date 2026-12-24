module
public import Proven.Arithmetic.Convolution
public import Proven.Trace.Construction.Clock
public import Human.Helpers.Core.BabyBearPrime

@[expose] public section
namespace Airbender.Bigint.Construction
open Arithmetic Trace.Construction
set_option warningAsError true

inductive Operation where
  | add | sub | reverseSub | lowProduct | highProduct | equal | copy
  deriving DecidableEq

def Operation.index : Operation → Nat
  | .add => 0 | .sub => 1 | .reverseSub => 2 | .lowProduct => 3
  | .highProduct => 4 | .equal => 5 | .copy => 7

def Operation.product : Operation → Bool
  | .lowProduct | .highProduct => true
  | _ => false

def Operation.additive : Operation → Bool
  | .add | .sub | .reverseSub | .copy => true
  | _ => false

structure Arguments where
  operation : Operation
  carry : Bool
  destination : BitVec 32
  sourcePointer : BitVec 32
  left : Fin 16 → BitVec 16
  right : Fin 16 → BitVec 16
  time : Nat
  previous : Fin 19 → Nat

def left (args : Arguments) (i : Fin 16) : Nat := (args.left i).toNat
def right (args : Arguments) (i : Fin 16) : Nat := (args.right i).toNat

def incoming (args : Arguments) : Nat := if args.operation.additive then args.carry.toNat else 0

def addLeft (args : Arguments) (i : Fin 16) : Nat := match args.operation with
  | .add | .sub | .equal => left args i
  | .reverseSub => right args i
  | _ => 0

def addRight (args : Arguments) (i : Fin 16) : Nat := match args.operation with
  | .add | .sub | .equal => right args i
  | .reverseSub => left args i
  | .copy => right args i
  | _ => 0

def subtracting (op : Operation) : Bool := match op with
  | .sub | .reverseSub | .equal => true
  | _ => false

def additiveCarry (args : Arguments) : Nat → Nat
  | 0 => incoming args
  | n + 1 => if h : n < 16 then
      if subtracting args.operation then
        if addLeft args ⟨n,h⟩ < addRight args ⟨n,h⟩ + additiveCarry args n then 1 else 0
      else (addLeft args ⟨n,h⟩ + addRight args ⟨n,h⟩ + additiveCarry args n) / 65536
    else 0

def additiveLimb (args : Arguments) (i : Fin 16) : Nat :=
  if subtracting args.operation then
    (addLeft args i + 65536 - (addRight args i + additiveCarry args i.val)) % 65536
  else (addLeft args i + addRight args i + additiveCarry args i.val) % 65536

/-- The multiplication helpers are computed on every opcode, as in the captured
    witness program, even when the architectural result uses another family. -/
def productCarry (args : Arguments) : Nat → Nat
  | 0 => 0
  | n + 1 => (multiplicationColumn (left args) (right args) n + productCarry args n) / 65536

def productAccumulator (args : Arguments) (i : Nat) : Nat :=
  multiplicationColumn (left args) (right args) i + productCarry args i

def productLimb (args : Arguments) (i : Nat) : Nat := productAccumulator args i % 65536

def selected (args : Arguments) (i : Fin 16) : Nat :=
  if args.operation.product then productLimb args i.val else additiveLimb args i

def written (args : Arguments) (i : Fin 16) : Nat := match args.operation with
  | .lowProduct => productLimb args i.val
  | .highProduct => productLimb args (16 + i.val)
  | .equal => left args i
  | _ => additiveLimb args i

def total (args : Arguments) : Nat := match args.operation with
  | .equal => ∑ i : Fin 16, additiveLimb args i
  | .lowProduct => ∑ i : Fin 16, productLimb args (16 + i.val)
  | _ => 0

def isZero (args : Arguments) : Nat := if total args = 0 then 1 else 0

def equalResult (args : Arguments) : Nat := isZero args * (1 - additiveCarry args 16)

def returned (args : Arguments) : Nat := match args.operation with
  | .add | .sub | .reverseSub | .copy => additiveCarry args 16
  | .lowProduct => 1 - isZero args
  | .equal => equalResult args
  | .highProduct => 0

end Airbender.Bigint.Construction
