module
public import Human.Compiler.LegacyPublicSetup
public import Human.Circuits.Keccak.Execution
public import Human.Compiler.WorkerCompleteness

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
open Arithmetic Trace NativeArithmetic WorkerCompleteness

/-- Complete native query coverage, resolution, chain grouping and table reads. -/
def SelectorClaims (selectors : List NativeLookups.Selector) : Prop :=
  NativeLookups.queryLocators Captures.Keccak.imported.circuit =
    .ok (selectors.map fun s => (s.gate,s.operand)) ∧
  selectors.all (fun selector =>
    match NativeLookups.select Captures.Keccak.imported.circuit selector with | .ok _ => true | .error _ => false) = true ∧
  NativeLookups.groupsAgree Captures.Keccak.imported.circuit selectors = true ∧
  NativeLookups.TableSidesRead Captures.Keccak.imported.circuit

/-- A complete participating legacy row, independently of the production worker registry. -/
structure Certificate where
  assignment : Nat → F
  physical : GKRAddress → F
  selectors : List NativeLookups.Selector
  arithmetic : Holds Captures.Keccak.imported.circuit physical
  placement : PlacementAgreement Captures.Keccak.imported.circuit physical assignment
  checked : SelectorClaims selectors
  lookups : NativeLookups.Arguments Captures.Keccak.imported.circuit selectors physical rows
  active : assignment 0 = 1

/-- Six canonical 64-bit lane inputs, represented by four little-endian limbs. -/
structure Operands where
  state : Keccak.ControlState
  pointer : BitVec 32
  limbs : Fin 6 → Vector Nat 4
  previous : Nat → Nat
  invocation : Nat

structure Operands.Admissible (x : Operands) : Prop where
  limbs : ∀ (lane : Fin 6) (limb : Fin 4), (x.limbs lane)[limb.val] < 65536
  pointer : x.pointer.toNat%256 = 0
  clock : x.invocation%4 = 1
  capacity : x.invocation+2 < Trace.timestampBase*Trace.timestampBase
  previous : ∀ j < 14, x.previous j < x.invocation+2

def Operands.read (x : Operands) (port : Nat) : Word :=
  if port = 0 then ⟨x.state.packed,0⟩ else if port = 1 then Word.ofBitVec x.pointer else
    let lane := x.limbs (Fin.ofNat 6 ((port-2)/2))
    ⟨lane[2*((port-2)%2)],lane[2*((port-2)%2)+1]⟩

def Operands.cell (x : Operands) (port : Nat) : Cell :=
  if port = 0 then .register 10 else if port = 1 then .register 11 else
    let indices := Keccak.Controller.rows (Fin.ofNat 4096 (x.state.packed+2048))
    let slot := indices[Fin.ofNat 6 ((port-2)/2)]
    .ram (x.pointer+BitVec.ofNat 32 (8*slot+4*((port-2)%2)))

/-- Native gates and exact lookup matching realize every ordered read, address
    and two-limb clock, with canonical writes and the seven Clean operation effects. -/
def Realizes (x : Operands) (native : Certificate) : Prop :=
  rawPair native.assignment #v[1,2] = WorkerCompleteness.clock x.invocation ∧
  (∀ i : Fin 14,
    let row : Delegation.Row babyBearModulus := ⟨.keccak,native.assignment⟩
    row.readWord i = x.read i.val ∧
    (readToken native.assignment row.ports[i.val]).address = (x.cell i.val).addressCode ∧
    (readToken native.assignment row.ports[i.val]).time = WorkerCompleteness.clock (x.previous i.val) ∧
    (row.writeToken row.ports[i.val]).word.Bounded ∧
    (row.writeToken row.ports[i.val]).time = WorkerCompleteness.clock (x.invocation+2)) ∧
  Keccak.Native.RowEffects native.assignment

def CompletenessClaim : Prop := ∀ x : Operands, x.Admissible → ∃ native, Realizes x native

def CompletenessSatisfiableClaim : Prop := ∃ x : Operands, x.Admissible ∧
  x.state.mode = 3 ∧ x.invocation = 524289 ∧ x.previous 0 = 524287 ∧
  (x.limbs 5)[0] = 1 ∧ ∃ native, Realizes x native ∧ Keccak.Native.writtenLane native.assignment 0 = 1 ∧ Keccak.Native.readLane native.assignment 0 = 0

end Airbender.Compiler.LegacyCompleteness
