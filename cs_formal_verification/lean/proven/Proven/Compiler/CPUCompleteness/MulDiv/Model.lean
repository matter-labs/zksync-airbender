module
public import Proven.Compiler.CPUCompleteness.MulDiv.SourceBridge
public import Proven.Compiler.CPUCompleteness.MulDiv.ProductNatural
public import Proven.UnifiedReduced.Modular.FrameConstruction.Arithmetic
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Natural
public import Proven.MulDiv.RVResult

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace UnifiedReduced Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

inductive Mode where | mul | mulhu | divu | remu
  deriving DecidableEq

def Mode.division : Mode → Bool | .divu | .remu => true | _ => false

def Mode.flag : Mode → Fin 4 → Nat
  | .mul => ![1,0,0,0] | .mulhu => ![0,1,0,0] | .divu => ![0,0,1,0] | .remu => ![0,0,0,1]

def Mode.op : Mode → RV.Op | .mul => .mul | .mulhu => .mulhu | .divu => .divu | .remu => .remu

def Mode.instruction (mode : Mode) (rd rs1 rs2 : RV.Reg) : RV.Instr := .op mode.op rd rs1 rs2

structure Arguments where
  left : BitVec 32
  right : BitVec 32
  old : BitVec 32

def natWord (n : Nat) : Word := ⟨n%65536,n/65536⟩

def quotient (mode : Mode) (args : Arguments) : Nat :=
  if mode.division then if args.right.toNat = 0 then 4294967295 else args.left.toNat/args.right.toNat
  else args.left.toNat

def remainder (mode : Mode) (args : Arguments) : Nat :=
  if mode.division then if args.right.toNat = 0 then args.left.toNat else args.left.toNat%args.right.toNat
  else 0

def qword (mode : Mode) (args : Arguments) : Word := natWord (quotient mode args)
def dword (args : Arguments) : Word := Word.ofBitVec args.right
def rword (mode : Mode) (args : Arguments) : Word := natWord (remainder mode args)
def low (mode : Mode) (args : Arguments) : Word := ProductConstruction.low (qword mode args) (dword args) (rword mode args)
def high (mode : Mode) (args : Arguments) : Word := ProductConstruction.high (qword mode args) (dword args) (rword mode args)
def carries (mode : Mode) (args : Arguments) : Fin 3 → Nat := ProductConstruction.carries (qword mode args) (dword args) (rword mode args)

def output (mode : Mode) (args : Arguments) : Word :=
  match mode with | .mul => low mode args | .mulhu => high mode args | .divu => qword mode args | .remu => rword mode args

def extra (mode : Mode) (args : Arguments) : Word :=
  match mode with | .mul => high mode args | .mulhu => low mode args | .divu => rword mode args | .remu => qword mode args

def comparison (mode : Mode) (args : Arguments) : Nat :=
  Standard.Construction.Arithmetic.subOutput (remainder mode args) args.right.toNat

def primary (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) : Nat → F
  | 0 => s.frame.pc.1 | 1 => s.frame.pc.2 | 2 => s.frame.clock.1 | 3 => s.frame.clock.2
  | 4 => 1 | 5 => s.frame.rs1 | 6 => s.frame.rs2 | 7 => s.frame.rd
  | 10 => mode.flag 0 | 11 => mode.flag 1 | 12 => mode.flag 2 | 13 => mode.flag 3
  | 14 => s.frame.nextPC.1 | 15 => s.frame.nextPC.2
  | 16 => s.frame.nextClock.1 | 17 => s.frame.nextClock.2
  | 18 => (s.frame.previous 0).1 | 19 => (s.frame.previous 0).2
  | 20 => (args.left.toNat%65536 : Nat) | 21 => (args.left.toNat/65536 : Nat)
  | 22 => (s.frame.previous 1).1 | 23 => (s.frame.previous 1).2
  | 24 => (args.right.toNat%65536 : Nat) | 25 => (args.right.toNat/65536 : Nat)
  | 26 => (args.old.toNat%65536 : Nat) | 27 => (args.old.toNat/65536 : Nat)
  | 28 => (output mode args).lo | 29 => (output mode args).hi
  | 30 => (s.frame.previous 2).1 | 31 => (s.frame.previous 2).2
  | 32 => if args.right.toNat = 0 then 1 else 0
  | 33 => ((dword args).lo%256 : Nat) | 34 => ((dword args).hi%256 : Nat)
  | 35 => ((qword mode args).lo%256 : Nat) | 36 => ((qword mode args).hi%256 : Nat)
  | 37 => (extra mode args).lo | 38 => (extra mode args).hi
  | 39 => (comparison mode args%65536 : Nat) | 40 => (comparison mode args/65536 : Nat)
  | 41 => carries mode args 0 | 42 => carries mode args 1 | 43 => carries mode args 2
  | 65 => s.frame.borrows 0 | 66 => s.frame.borrows 1 | 67 => s.frame.borrows 2
  | _ => 0

/-- All captured Define rows are evaluated from primary architectural inputs. -/
def materialize (w : Nat → F) : Nat → F :=
  let mul := w 10+w 11
  let division := w 12+w 13
  fun i => match i with
  | 44 => division*w 32
  | 45 => w 10*w 28+w 11*w 37+division*w 20
  | 46 => w 10*w 29+w 11*w 38+division*w 21
  | 47 => w 11*w 28+w 10*w 37 | 48 => w 11*w 29+w 10*w 38
  | 49 => mul*w 20+w 12*w 28+w 13*w 37
  | 50 => mul*w 21+w 12*w 29+w 13*w 38
  | 51 => w 12*w 37+w 13*w 28 | 52 => w 12*w 38+w 13*w 29
  | 53 => (mul+division)*w 24 | 54 => (mul+division)*w 25
  | 55 => division
  | 56 => w 39 | 57 => w 40 | 58 => w 33 | 59 => w 34 | 60 => w 35 | 61 => w 36
  | 62 => w 41 | 63 => w 42 | 64 => w 43
  | _ => w i

def assignment (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) : Nat → F :=
  materialize (primary mode s args)

end Airbender.Compiler.CPUCompleteness.MulDiv
