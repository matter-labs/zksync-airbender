module
public import Human.Compiler.WorkerCertificates
public import Human.Helpers.Delegation.ArchitecturalABI
public import Human.Helpers.UnifiedReduced.MemoryMap

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness
open Arithmetic Trace ArchitecturalWorker NativeArithmetic
set_option autoImplicit false

def family : Spec → NativeWorkerLookups.Family
  | .bigint .. => .bigint | .blakeG => .blakeG | .blakeRound .. => .blakeRound

abbrev clock : Nat → F × F := Trace.clock

def inputToken (before : RV.State) (previous : Cell → Nat) (cell : Cell) : MemoryToken babyBearModulus :=
  let word := Word.ofBitVec ((cell.readRV before).getD 0)
  ⟨cell.addressCode,clock (previous cell),Nat.pair word.lo word.hi⟩

/-- Apply the native outputs in their imported port order. -/
def applyOutputs (before : RV.State) : List (Cell × BitVec 32) → RV.State
  | [] => before
  | (cell,value) :: rest =>
    let next := if cell.readRV before = some value then before else
      match cell with
      | .register reg => before.setReg reg value
      | .ram address => before.store address value 4
    applyOutputs next rest

/-- Every native port is bound to the architectural ABI, and its outputs give
    the actual successful guest step. All native equations and lookups are carried
    by the certificate; none are hypotheses of completeness. -/
structure Realizes (spec : Spec) (before after : RV.State) (time : Nat) (previous : Cell → Nat)
    (native : WorkerCertificate) : Prop where
  family : native.family = WorkerCompleteness.family spec
  row : ∃ row : Delegation.Row babyBearModulus, native.standardRow = some row ∧
    ∃ locations : Fin row.ports.size → Cell,
      (List.finRange row.ports.size).map locations = (List.finRange spec.portCount).map (spec.locations before) ∧
      (∀ i : Fin row.ports.size, readToken row.assignment row.ports[i] = inputToken before previous (locations i)) ∧
      (∀ i : Fin row.ports.size, (row.writeToken row.ports[i]).word.Bounded ∧ (row.writeToken row.ports[i]).time = clock (time+3)) ∧
      Delegation.Requests.fulfillment row = ⟨spec.kind.csr.toNat,clock (time+1)⟩ ∧
      RV.Same after ((applyOutputs before ((List.finRange row.ports.size).map fun i =>
        (locations i,(row.writeToken row.ports[i]).word.toBitVec))).setPC (before.pc+4))

/-- Pure architectural premises, shared by the three worker circuit claims. -/
structure Inputs (spec : Spec) (cells : List Cell) (before after : RV.State)
    (time : Nat) (previous : Cell → Nat) : Prop where
  abi : spec.Admissible cells before
  aligned : ∀ cell ∈ cells, cell.Aligned
  registers : ∀ reg, Cell.register reg ∈ cells
  history : ∀ cell, previous cell < time
  clock : time%4 = 0
  capacity : time+4 < Trace.timestampBase*Trace.timestampBase
  fetched : RV.decode (RV.read before.rom before.pc 4) = some (.delegate spec.kind)
  stepped : RV.stepAt RV.ROM_END before = some after

abbrev Complete (spec : Spec) : Prop :=
  ∀ (cells : List Cell) (before after : RV.State) (time : Nat) (previous : Cell → Nat),
    Inputs spec cells before after time previous → ∃ native, Realizes spec before after time previous native

def BigintCompletenessClaim : Prop :=
  ∀ op carry (cells : List Cell) (before after : RV.State) (time : Nat) (previous : Cell → Nat),
    Inputs (.bigint op carry) cells before after time previous →
      ∃ native, Realizes (.bigint op carry) before after time previous native

def BlakeGCompletenessClaim : Prop :=
  ∀ (cells : List Cell) (before after : RV.State) (time : Nat) (previous : Cell → Nat),
    Inputs .blakeG cells before after time previous → ∃ native, Realizes .blakeG before after time previous native

def BlakeRoundCompletenessClaim : Prop :=
  ∀ round flags (cells : List Cell) (before after : RV.State) (time : Nat) (previous : Cell → Nat),
    Inputs (.blakeRound round flags) cells before after time previous →
      ∃ native, Realizes (.blakeRound round flags) before after time previous native

/-- A successful guest call produces a participating native row with those inputs and outputs. -/
def Example (spec : Spec) : Prop :=
  ∃ cells before after, Inputs spec cells before after 4 (fun _ => 0) ∧
    ∃ native, Realizes spec before after 4 (fun _ => 0) native

def BigintCompletenessSatisfiableClaim : Prop :=
  ∃ cells before after, Inputs (.bigint .copy true) cells before after 4 (fun _ => 0) ∧
    ∃ native, Realizes (.bigint .copy true) before after 4 (fun _ => 0) native

def BlakeGCompletenessSatisfiableClaim : Prop :=
  ∃ cells before after, Inputs .blakeG cells before after 4 (fun _ => 0) ∧
    ∃ native, Realizes .blakeG before after 4 (fun _ => 0) native

def BlakeRoundCompletenessSatisfiableClaim : Prop :=
  ∃ cells before after, Inputs (.blakeRound 0 0) cells before after 4 (fun _ => 0) ∧
    ∃ native, Realizes (.blakeRound 0 0) before after 4 (fun _ => 0) native

end Airbender.Compiler.WorkerCompleteness
