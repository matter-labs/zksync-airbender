module
public import Proven.NonVacuous.Blake2RoundSpan.Row
public import Proven.Trace.Construction.WorkerClockTransport

@[expose] public section
namespace Airbender.Blake2Round.Construction
open Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

abbrev RowInput := NonVacuous.Blake2RoundSpan.RowInput

def seed (x : RowInput) : RowInput := {x with previous := fun _ => 0,invocation := 1}

/-- Operand bounds and architectural clocks over the full native domain. -/
structure Valid (x : RowInput) : Prop where
  operands : (seed x).Valid
  aligned : x.invocation%4 = 1
  capacity : x.invocation+2 < 524288*524288
  previous : ∀ j < 43, x.previous j < x.invocation+2

def predecessors (x : RowInput) (i : Nat) : Nat := x.previous i

def assignment (x : RowInput) : Nat → ZMod babyBearModulus :=
  WorkerClock.assignment 632 43 x.invocation (predecessors x) (seed x).assignment

noncomputable def equations : List (Expression (ZMod babyBearModulus)) :=
  FlatOperation.constraints (Blake2Round.importedConstraints Blake2Round.setupTable)

noncomputable def coreLookups : List (Lookup (ZMod babyBearModulus)) :=
  FlatOperation.lookups (Blake2Round.importedConstraints Blake2Round.setupTable)

def clockLookups : List (Lookup (ZMod babyBearModulus)) :=
  FlatOperation.lookups (Blake2Round.importedConstraintsTimestampLookups (p := babyBearModulus))

end Airbender.Blake2Round.Construction
