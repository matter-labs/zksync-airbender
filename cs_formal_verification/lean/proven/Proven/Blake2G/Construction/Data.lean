module
public import Proven.NonVacuous.Blake2GSpan.Row
public import Proven.Trace.Construction.WorkerClockTransport

@[expose] public section
namespace Airbender.Blake2G.Construction
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

abbrev RowInput := NonVacuous.Blake2GSpan.RowInput

def seed (x : RowInput) : RowInput := {x with previous := fun _ => 0,invocation := 1}

/-- Operand bounds and architectural clocks over the full native domain. -/
structure Valid (x : RowInput) : Prop where
  operands : (seed x).Valid
  aligned : x.invocation%4 = 1
  capacity : x.invocation+2 < 524288*524288
  previous : ∀ j, x.previous j < x.invocation+2

def predecessors (x : RowInput) (i : Nat) : Nat := x.previous (Fin.ofNat 9 i)

def assignment (x : RowInput) : Nat → ZMod babyBearModulus :=
  WorkerClock.assignment 83 9 x.invocation (predecessors x) (seed x).assignment

def equations : List (Expression (ZMod babyBearModulus)) :=
  FlatOperation.constraints (Blake2G.importedConstraints (Blake2G.setupTable Control.controllerRows))

def coreLookups : List (Lookup (ZMod babyBearModulus)) :=
  FlatOperation.lookups (Blake2G.importedConstraints (Blake2G.setupTable Control.controllerRows))

def clockLookups : List (Lookup (ZMod babyBearModulus)) :=
  FlatOperation.lookups (Blake2G.importedConstraintsTimestampLookups (p := babyBearModulus))

end Airbender.Blake2G.Construction
