module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Natural
public import Proven.UnifiedReduced.Standard.Construction.Nop.Model

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option maxRecDepth 32768

inductive Mode where
  | add | sub | triAdd | addImmediate | lui | auipc
  deriving DecidableEq

def Mode.selector : Mode → Nat
  | .add | .addImmediate | .lui => 11 | .sub => 12 | .triAdd => 20 | .auipc => 13

def Mode.usesImmediate : Mode → Bool
  | .addImmediate | .lui | .auipc => true | _ => false

def Mode.readsFirst : Mode → Bool
  | .lui | .auipc => false | _ => true

structure Arguments where
  first : BitVec 32
  second : BitVec 32
  old : BitVec 32
  immediate : BitVec 32

def readFirst (mode : Mode) (args : Arguments) : Nat := if mode.readsFirst then args.first.toNat else 0
def readSecond (mode : Mode) (args : Arguments) : Nat := if mode.usesImmediate then 0 else args.second.toNat
def leftValue (mode : Mode) (pc : Nat) (args : Arguments) : Nat :=
  if mode = .auipc then pc else readFirst mode args
def rightValue (mode : Mode) (args : Arguments) : Nat :=
  if mode.usesImmediate then args.immediate.toNat else readSecond mode args
def extraValue (mode : Mode) (args : Arguments) : Nat := if mode = .triAdd then args.old.toNat else 0

def result (mode : Mode) (pc : Nat) (args : Arguments) : Nat :=
  let a := leftValue mode pc args
  let b := rightValue mode args
  if mode = .sub then subOutput a b else output a b (extraValue mode args)

def carryLow (mode : Mode) (pc : Nat) (args : Arguments) : Nat :=
  let a := leftValue mode pc args
  let b := rightValue mode args
  if mode = .sub then borrowLow a b else first (lowCount a b (extraValue mode args))

def carryHigh (mode : Mode) (pc : Nat) (args : Arguments) : Nat :=
  let a := leftValue mode pc args
  let b := rightValue mode args
  if mode = .sub then borrowHigh a b else first (highCount a b (extraValue mode args))

def extraLow (mode : Mode) (pc : Nat) (args : Arguments) : Nat :=
  if mode = .triAdd then second (lowCount (leftValue mode pc args) (rightValue mode args) args.old.toNat) else 0

def extraHigh (mode : Mode) (pc : Nat) (args : Arguments) : Nat :=
  if mode = .triAdd then second (highCount (leftValue mode pc args) (rightValue mode args) args.old.toNat) else 0

def assignment {p : Nat} (mode : Mode) (pc : Nat) (args : Arguments) (i : Nat) : ZMod p :=
  if i = mode.selector then 1 else
  match i with
  | 4 => 1
  | 8 => if mode.usesImmediate then (args.immediate.toNat % 65536 : Nat) else 0
  | 9 => if mode.usesImmediate then (args.immediate.toNat / 65536 : Nat) else 0
  | 36 => (readFirst mode args % 65536 : Nat) | 37 => (readFirst mode args / 65536 : Nat)
  | 42 => (readSecond mode args % 65536 : Nat) | 43 => (readSecond mode args / 65536 : Nat)
  | 48 => (args.old.toNat % 65536 : Nat) | 49 => (args.old.toNat / 65536 : Nat)
  | 50 => (result mode pc args % 65536 : Nat) | 51 => (result mode pc args / 65536 : Nat)
  | 52 => (carryHigh mode pc args : Nat) | 53 => (carryLow mode pc args : Nat)
  | 54 => (extraLow mode pc args : Nat) | 55 => (extraHigh mode pc args : Nat)
  | 78 => (readFirst mode args : ZMod p) * readSecond mode args * (4294967296 : ZMod p)⁻¹ + babyBearModulus
  | _ => 0

def v {p : Nat} (i : Nat) : Expression (ZMod p) := .var ⟨i⟩
def add {p : Nat} := Expression.add (F := ZMod p)
def mul {p : Nat} := Expression.mul (F := ZMod p)
def sub {p : Nat} (a b : Expression (ZMod p)) := add a (mul (.const (-1)) b)
def word {p : Nat} (i : Nat) : Expression (ZMod p) := add (v i) (mul (.const 65536) (v (i + 1)))

def symbols {p : Nat} (mode : Mode) (i : Nat) : Expression (ZMod p) :=
  if i ∈ Modular.FrameConstruction.columns then v (coordinate i) else
  if i = mode.selector then .const 1 else
  if i ∈ [48,49,50,51,52,53] then v i else
  if i ∈ [54,55] then if mode = .triAdd then v i else .const 0 else
  if i ∈ [36,37] then if mode.readsFirst then v i else .const 0 else
  if i ∈ [42,43] then if mode.usesImmediate then .const 0 else v i else
  if i ∈ [8,9] then if mode.usesImmediate then v i else .const 0 else
  if i = 78 then
    let a := if mode.readsFirst then word 36 else .const 0
    let b := if mode.usesImmediate then .const 0 else word 42
    add (mul (mul a b) (.const (4294967296 : ZMod p)⁻¹)) (.const babyBearModulus) else
  if i = 4 then .const 1 else .const 0

def residual (profile : Profile) (mode : Mode) (i : Nat) : Expression (ZMod profile.modulus) :=
  let lo := if mode = .auipc then v 0 else if mode.readsFirst then v 36 else .const 0
  let hi := if mode = .auipc then v 1 else if mode.readsFirst then v 37 else .const 0
  let rlo := if mode.usesImmediate then v 8 else v 42
  let rhi := if mode.usesImmediate then v 9 else v 43
  let dlo := if mode = .triAdd then v 48 else .const 0
  let dhi := if mode = .triAdd then v 49 else .const 0
  let lc := add (v 53) (if mode = .triAdd then v 54 else .const 0)
  let hc := add (v 52) (if mode = .triAdd then v 55 else .const 0)
  if i = 4 then
    if mode = .sub then sub (sub (add (v 50) rlo) lo) (mul (.const 65536) (v 53)) else
      sub (sub (add (add lo rlo) dlo) (v 50)) (mul (.const 65536) lc) else
  if i = 5 then
    if mode = .sub then sub (sub (add (add (v 51) rhi) (v 53)) hi) (mul (.const 65536) (v 52)) else
      sub (sub (add (add (add hi rhi) dhi) lc) (v 51)) (mul (.const 65536) hc) else
  if i = 110 then mul (v 52) (sub (v 52) (.const 1)) else
  if i = 111 then mul (v 53) (sub (v 53) (.const 1)) else
  if i = 112 ∧ mode = .triAdd then mul (v 54) (sub (v 54) (.const 1)) else
  if i = 113 ∧ mode = .triAdd then mul (v 55) (sub (v 55) (.const 1)) else
  Nop.residual profile i

def check (profile : Profile) (mode : Mode) : Bool :=
  (List.range 120).all (fun i =>
    let e := (Modular.FrameConstruction.equations profile)[i]?.getD (.const 0)
    (CleanExpression.inputs e).all (fun j => decide (j < 137)) &&
      (CleanExpression.inputs (substitute (symbols mode) e)).all (fun j => decide (j < 137)) &&
      (CleanExpression.inputs (residual profile mode i)).all (fun j => decide (j < 137)) &&
      equal (CleanExpression.polynomial Nop.slot (substitute (symbols mode) e))
        (CleanExpression.polynomial Nop.slot (residual profile mode i)))

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
