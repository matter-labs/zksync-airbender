module
public import Human.Helpers.Delegation.Memory
public import Human.Circuits.Blake2G.Tables.Controller
public import Human.Helpers.Context.RVPooledBoundary

@[expose] public section
namespace Airbender.Trace.ArchitecturalWorker
open Arithmetic

inductive BigintOperation where
  | add | sub | reverseSub | lowProduct | highProduct | equal | copy

def BigintOperation.index : BigintOperation → Nat
  | .add => 0 | .sub => 1 | .reverseSub => 2 | .lowProduct => 3
  | .highProduct => 4 | .equal => 5 | .copy => 7

inductive Spec where
  | bigint (operation : BigintOperation) (carry : Bool)
  | blakeG
  | blakeRound (round : Fin 10) (flags : Fin 8)

def Spec.kind : Spec → RV.DelegationKind
  | .bigint .. => .bigint | .blakeG => .blakeG | .blakeRound .. => .blakeRound

def Spec.portCount : Spec → Nat
  | .bigint .. => 19 | .blakeG => 9 | .blakeRound .. => 43

def ram (pointer : RV.Word) (offset : Nat) : Cell := .ram (BitVec.ofNat 32 (pointer.toNat+4*offset))

def gControl (before : RV.State) : Vector Nat 7 :=
  Blake2G.Control.controllerRows ⟨256+(before.getReg 12).toNat%256,by omega⟩

/-- The cells addressed by the guest ABI, in architectural operand order. -/
def Spec.locations (spec : Spec) (before : RV.State) : Fin spec.portCount → Cell :=
  match spec with
  | .bigint .. => fun i =>
    if i.val = 0 then .register 10 else if i.val < 9 then ram (before.getReg 10) (i.val-1)
    else if i.val = 9 then .register 11 else if i.val < 18 then ram (before.getReg 11) (i.val-10) else .register 12
  | .blakeG => ![.register 10,ram (before.getReg 10) (gControl before)[1],ram (before.getReg 10) (gControl before)[2],
      ram (before.getReg 10) (gControl before)[3],ram (before.getReg 10) (gControl before)[4],.register 11,
      ram (before.getReg 11) (gControl before)[5],ram (before.getReg 11) (gControl before)[6],.register 12]
  | .blakeRound .. => fun i =>
    if i.val = 0 then .register 10 else if i.val < 25 then ram (before.getReg 10) (i.val-1)
    else if i.val = 25 then .register 11 else if i.val < 42 then ram (before.getReg 11) (i.val-26) else .register 12

def Spec.control (spec : Spec) (before : RV.State) : Prop := match spec with
  | .bigint op carry => Word.ofBitVec (before.getReg 12) = ⟨2^op.index+64*carry.toNat,0⟩
  | .blakeG => (before.getReg 12).toNat < 256
  | .blakeRound round flags => Word.ofBitVec (before.getReg 12) = ⟨0,flags.val+8*2^round.val⟩

def Spec.alignment : Spec → Nat × Nat
  | .bigint .. => (32,32) | .blakeG => (64,64) | .blakeRound .. => (128,64)

/-- Canonical control, aligned pointers and distinct tracked architectural cells.
    These conditions contain no circuit assignment, native row or permutation. -/
structure Spec.Admissible (spec : Spec) (cells : List Cell) (before : RV.State) : Prop where
  control : spec.control before
  stateAligned : (before.getReg 10).toNat%spec.alignment.1 = 0
  messageAligned : (before.getReg 11).toNat%spec.alignment.2 = 0
  distinct : ((List.finRange spec.portCount).map (spec.locations before)).Nodup
  covered : ∀ i, spec.locations before i ∈ cells

end Airbender.Trace.ArchitecturalWorker
