module
public import Human.Compiler.WorkerCompleteness

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.Split
open Arithmetic Trace Keccak.Split
set_option autoImplicit false

def portCount (kind : Kind) : Nat := 2+2*Call.slotCount kind

def family : Kind → NativeWorkerLookups.Family
  | .columnParity => .columnParity | .thetaRho => .thetaRho | .chi5 => .chi5

structure Operands (kind : Kind) where
  index : Fin 361
  kind : kindAt index.val = kind
  pointer : BitVec 32
  lanes : Vector Nat 7
  previous : Nat → Nat
  invocation : Nat

def representative (kind : Kind) (port : Nat) : Nat := match kind with
  | .columnParity => port
  | .thetaRho => if port < 2 then 0 else if port < 12 then 2 else if port < 14 then 12 else 14
  | .chi5 => if port < 2 then 0 else 2+2*((port-2)/2)

/-- The distances hardwired by the grouped timestamp layouts, in calls. -/
def distance (kind : Kind) (index port : Nat) : Nat :=
  if port < 2 then 1 else match kind with
  | .columnParity => 0
  | .thetaRho => if port < 12 then 5 else if port < 14 then
      (if index%5 = 0 then 1 else if index%5 = 1 then 6 else 2)
    else if index%5 < 3 then 4 else 3
  | .chi5 => 5+index%5-(port-2)/2

structure Operands.Admissible {kind : Kind} (x : Operands kind) : Prop where
  aligned : x.pointer.toNat%256 = 0
  lanes : ∀ lane : Fin 7, x.lanes[lane] < 2^64
  unused : ∀ lane : Fin 7, Call.slotCount kind ≤ lane.val → x.lanes[lane] = 0
  clock : x.invocation%4 = 1
  capacity : x.invocation+2 < Trace.timestampBase*Trace.timestampBase
  previous : ∀ j < portCount kind, x.previous j < x.invocation+2
  groups : ∀ j < portCount kind, x.previous j = x.previous (representative kind j)
  schedule : kind = .columnParity ∨ ∀ j < portCount kind,
    x.previous j+4*distance kind x.index.val j = x.invocation+2

def Operands.read {kind : Kind} (x : Operands kind) (port : Nat) : Word :=
  if port = 0 then ⟨controlAt x.index.val,0⟩ else if port = 1 then Word.ofBitVec x.pointer else
    Word.ofBitVec (Call.half (x.lanes.toList.getD ((port-2)/2) 0) (decide (port%2 = 1)))

def Operands.cell {kind : Kind} (x : Operands kind) (port : Nat) : Cell :=
  if port = 0 then .register 10 else if port = 1 then .register 11 else
    Call.laneCell x.pointer ((Call.slots x.index).toList.getD ((port-2)/2) 0) (decide (port%2 = 1))

/-- Exact ABI reads, addresses and two-limb clocks, with the specified call's
    lane result, for a complete participating native cached row. -/
def Realizes {kind : Kind} (x : Operands kind) (native : WorkerCertificate) : Prop :=
  native.family = family kind ∧ ∃ row : Native.Row babyBearModulus, native.splitRow = some row ∧
    row.kind = kind ∧ row.ports.size = portCount kind ∧ row.readLanes = x.lanes ∧
    rawPair row.assignment row.columns.invocation = clock x.invocation ∧
    (∀ i : Fin row.ports.size, row.readWord i.val = x.read i.val ∧
      (readToken row.assignment row.ports[i]).address = (x.cell i.val).addressCode ∧
      (readToken row.assignment row.ports[i]).time = clock (x.previous i.val) ∧
      (row.writeToken row.ports[i]).word.Bounded ∧ (row.writeToken row.ports[i]).time = clock (x.invocation+2)) ∧
    row.writtenLanes = Call.result x.index x.lanes

def Complete (kind : Kind) : Prop := ∀ x : Operands kind, x.Admissible → ∃ native, Realizes x native

def Example (kind : Kind) : Prop := ∃ x : Operands kind,
  x.Admissible ∧ x.invocation = 524289 ∧ x.previous 0 = 524287 ∧ x.lanes[0] = 1 ∧ ∃ native, Realizes x native

def ParityCompletenessClaim : Prop := ∀ x : Operands .columnParity, x.Admissible → ∃ native, Realizes x native
def ThetaRhoCompletenessClaim : Prop := ∀ x : Operands .thetaRho, x.Admissible → ∃ native, Realizes x native
def Chi5CompletenessClaim : Prop := ∀ x : Operands .chi5, x.Admissible → ∃ native, Realizes x native

def ParityCompletenessSatisfiableClaim : Prop := ∃ x : Operands .columnParity,
  x.Admissible ∧ x.invocation = 524289 ∧ x.previous 0 = 524287 ∧ x.lanes[0] = 1 ∧ ∃ native, Realizes x native

def ThetaRhoCompletenessSatisfiableClaim : Prop := ∃ x : Operands .thetaRho,
  x.Admissible ∧ x.invocation = 524289 ∧ x.previous 0 = 524287 ∧ x.lanes[0] = 1 ∧ ∃ native, Realizes x native

def Chi5CompletenessSatisfiableClaim : Prop := ∃ x : Operands .chi5,
  x.Admissible ∧ x.invocation = 524289 ∧ x.previous 0 = 524287 ∧ x.lanes[0] = 1 ∧ ∃ native, Realizes x native

end Airbender.Compiler.WorkerCompleteness.Split
