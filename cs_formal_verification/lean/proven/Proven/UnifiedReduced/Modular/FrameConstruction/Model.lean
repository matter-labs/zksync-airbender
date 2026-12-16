module
public import Proven.UnifiedReduced.Modular.RowConstructionCommon
public import Proven.GKRProtocol.CleanArithmetic

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true

/-- Arbitrary architectural frame data; arithmetic operands and the guest result are
    supplied by the already constructed modular row. -/
structure Frame (F : Type) where
  pc : F × F
  nextPC : F × F
  clock : F × F
  nextClock : F × F
  pcCarry : F
  rs1 : F
  rs2 : F
  rd : F
  previous : Fin 3 → F × F
  borrows : Fin 3 → F

def Frame.apply (frame : Frame F) (base : Nat → F) : Nat → F
  | 0 => frame.pc.1 | 1 => frame.pc.2
  | 2 => frame.clock.1 | 3 => frame.clock.2
  | 5 => frame.rs1 | 6 | 38 => frame.rs2 | 7 | 44 => frame.rd
  | 30 => frame.nextPC.1 | 31 => frame.nextPC.2
  | 32 => frame.nextClock.1 | 33 => frame.nextClock.2
  | 34 => (frame.previous 0).1 | 35 => (frame.previous 0).2
  | 40 => (frame.previous 1).1 | 41 => (frame.previous 1).2
  | 46 => (frame.previous 2).1 | 47 => (frame.previous 2).2
  | 122 => frame.pcCarry
  | 123 => frame.borrows 0 | 124 => frame.borrows 1 | 125 => frame.borrows 2
  | i => base i

def columns : List Nat := [0,1,2,3,5,6,7,30,31,32,33,34,35,38,40,41,44,46,47,122,123,124,125]

def coordinate (i : Nat) : Nat := if i = 38 then 6 else if i = 44 then 7 else i

def arithmeticColumns : List Nat := [36,37,42,43,48,49,50,51,53,54,55,56,57,58,74,75,78]

/-- A symbolic view retains arbitrary arithmetic values but fixes the selector and
    helper constants of the modular constructor. -/
def symbolicBase {p : Nat} (op : Opcode) (i : Nat) : Expression (ZMod p) :=
  if i = op.selector + 1 then .const 1 else
  if i ∈ arithmeticColumns then .var ⟨i⟩ else
  .const (match i with
    | 2 | 30 => 4
    | 4 | 5 | 52 | 123 | 124 | 125 => 1
    | 6 | 38 => 2
    | 7 | 44 => 3
    | 32 => 8
    | _ => 0)

def symbolicFrame {p : Nat} (op : Opcode) (i : Nat) : Expression (ZMod p) :=
  if i ∈ columns then .var ⟨137 + coordinate i⟩ else symbolicBase op i

def substitute (bank : Nat → Expression F) : Expression F → Expression F
  | .var v => bank v.index
  | .const c => .const c
  | .add a b => .add (substitute bank a) (substitute bank b)
  | .mul a b => .mul (substitute bank a) (substitute bank b)

theorem substitute_eval [Field F] (bank : Nat → Expression F) (e : Expression F) (env : Environment F) :
    (substitute bank e).eval env = e.eval {env with get := fun i => (bank i).eval env} := by
  induction e <;> simp_all [substitute, Expression.eval]

def exceptional : List Nat := [85,86,89,90,116,117,118,119]

end Airbender.UnifiedReduced.Modular.FrameConstruction
