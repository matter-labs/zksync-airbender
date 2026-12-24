module
public import Proven.UnifiedReduced.Standard.Construction.Control.Certificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

inductive Mode where | jal | jalr | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq

def Mode.family : Mode → Family | .jal => .jal | .jalr => .jalr | _ => .branch
def Mode.tag : Mode → Nat | .bne => 1 | .blt => 4 | .bge => 5 | .bltu => 6 | .bgeu => 7 | _ => 0
def Mode.condition : Mode → RV.Cond
  | .bne => .ne | .blt => .lt | .bge => .ge | .bltu => .ltu | .bgeu => .geu | _ => .eq

abbrev Arguments := Comparison.Arguments

def readFirst (mode : Mode) (args : Arguments) : Nat := if mode.family = .jal then 0 else args.first.toNat
def readSecond (mode : Mode) (args : Arguments) : Nat := if mode.family = .branch then args.second.toNat else 0

def difference (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  if mode.family = .branch then Arithmetic.subOutput (readFirst mode args) (readSecond mode args)
  else (s.pc + 4) % 4294967296

def lowBorrow (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  if mode.family = .branch then Arithmetic.borrowLow (readFirst mode args) (readSecond mode args)
  else carry 65536 s.pc

def highBorrow (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  if mode.family = .branch then Arithmetic.borrowHigh (readFirst mode args) (readSecond mode args)
  else (s.pc + 4) / 4294967296

def zeroBit (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  if difference mode s args % 65536 + difference mode s args / 65536 = 0 then 1 else 0

def key (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  readSecond mode args / 65536 / 32768 + 2 * (readFirst mode args / 65536 / 32768) +
    4 * highBorrow mode s args + 8 * zeroBit mode s args + 16 * mode.tag

def resolved (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  Verification.conditionalValue (Setup.conditionalKey (key mode s args))

def increment (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  if mode.family = .branch then (if resolved mode s args = 1 then args.immediate.toNat else 4)
  else args.immediate.toNat

def base (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  if mode.family = .jalr then readFirst mode args else s.pc

def target (mode : Mode) (s : Parameters) (args : Arguments) : Nat :=
  (base mode s args + increment mode s args) % 4294967296

def cleanFrame {p : Nat} (mode : Mode) (s : Parameters) (args : Arguments) : Frame (ZMod p) :=
  {s.frame with nextPC := ((target mode s args % 65536 - target mode s args % 65536 % 4 : Nat),
    (target mode s args / 65536 : Nat))}

def output (mode : Mode) (zero : Bool) (s : Parameters) : BitVec 32 :=
  if discarded mode.family zero then 0 else BitVec.ofNat 32 (s.pc + 4)

def raw {p : Nat} (mode : Mode) (s : Parameters) (args : Arguments) : Nat → ZMod p
  | 8 => (args.immediate.toNat % 65536 : Nat) | 9 => (args.immediate.toNat / 65536 : Nat)
  | 10 => mode.tag
  | 36 => (readFirst mode args % 65536 : Nat) | 37 => (readFirst mode args / 65536 : Nat)
  | 42 => (readSecond mode args % 65536 : Nat) | 43 => (readSecond mode args / 65536 : Nat)
  | 48 => (args.old.toNat % 65536 : Nat) | 49 => (args.old.toNat / 65536 : Nat)
  | 52 => lowBorrow mode s args | 53 => highBorrow mode s args
  | 54 => ((base mode s args % 65536 + increment mode s args % 65536) / 65536 : Nat)
  | 55 => ((base mode s args + increment mode s args) / 4294967296 : Nat)
  | 56 => (target mode s args % 65536 / 2 % 2 : Nat)
  | 57 => zeroBit mode s args
  | 58 => (readFirst mode args / 65536 / 32768 : Nat)
  | 59 => resolved mode s args
  | 61 => (readSecond mode args / 65536 / 32768 : Nat)
  | 64 => (target mode s args % 65536 : Nat)
  | 74 => (difference mode s args % 65536 : Nat) | 75 => (difference mode s args / 65536 : Nat)
  | _ => 0

def assignment (profile : Profile) (mode : Mode) (zero : Bool) (s : Parameters) (args : Arguments) : Nat → ZMod profile.modulus :=
  materialize profile mode.family zero ((cleanFrame mode s args).apply (raw mode s args))

end Airbender.UnifiedReduced.Standard.Construction.Control
