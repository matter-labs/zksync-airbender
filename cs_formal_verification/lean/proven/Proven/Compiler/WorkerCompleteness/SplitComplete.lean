module
public import Proven.Compiler.WorkerCompleteness.SplitClocks

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.SplitComplete
open Arithmetic Trace Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal bindings supplied by the operand constructors, never a public premise. -/
structure View {kind : Kind} (x : Split.Operands kind) where
  native : WorkerCertificate
  row : Native.Row babyBearModulus
  family : native.family = Split.family kind
  submitted : native.splitRow = some row
  selected : row.kind = kind
  size : row.ports.size = Split.portCount kind
  source : FlatOperation.ConstraintsHoldFlat (Verification.environment row.assignment) row.constraints
  active : row.assignment row.columns.execute = 1
  reads : ∀ j, j < Split.portCount kind → row.readWord j = x.read j
  addresses : ∀ i : Fin row.ports.size, (readToken row.assignment row.ports[i.val]).address = (x.cell i.val).addressCode
  invocation : rawPair row.assignment row.columns.invocation = clock x.invocation
  previous : ∀ i : Fin row.ports.size, (readToken row.assignment row.ports[i.val]).time = clock (x.previous i.val)
  writes : ∀ i : Fin row.ports.size, (row.writeToken row.ports[i.val]).time = clock (x.invocation+2)

theorem complete {kind : Kind} (x : Split.Operands kind) (admissible : x.Admissible) (view : View x) :
    ∃ native, Split.Realizes x native := by
  have readBounds : ∀ port ∈ view.row.ports, (readToken view.row.assignment port).word.Bounded := by
    intro port member
    obtain ⟨i,bound,rfl⟩ := Array.mem_iff_getElem.mp member
    have readWord : view.row.readWord i = (readToken view.row.assignment view.row.ports[i]).word := by
      simp only [Native.Row.readWord,Array.getElem?_eq_getElem bound]
    rw [←readWord,view.reads i (by rw [←view.size]; exact bound)]
    exact SplitInputs.read_bounded x i
  have writeBounds := Native.Proofs.row_facts.writes view.row view.source view.active readBounds
  have effects := Native.Proofs.row_facts.effects view.row view.source view.active readBounds
  have lanes := SplitViews.lanes x admissible view.row view.selected view.reads
  refine ⟨view.native,view.family,view.row,view.submitted,view.selected,view.size,lanes,view.invocation,?_,?_⟩
  · intro i
    exact ⟨view.reads i.val (by rw [←view.size]; exact i.isLt),view.addresses i,view.previous i,
      writeBounds _ (Array.getElem_mem i.isLt),view.writes i⟩
  · obtain ⟨actual,_,control,_,result⟩ := effects
    have input := view.reads 0 (by unfold Split.portCount; omega)
    have zero : x.read 0 = ⟨controlAt x.index.val,0⟩ := rfl
    rw [zero] at input
    have sameControl := congrArg Word.lo (control.symm.trans input)
    have same : actual = x.index := Fin.ext (SetupProofs.controlAt_inj actual.isLt x.index.isLt sameControl)
    subst actual
    rw [lanes] at result
    exact result.symm

noncomputable def parity (x : Split.Operands .columnParity) (h : x.Admissible) : View x where
  native := SplitInputs.parity x h
  row := ⟨.columnParity,Parity.assignment (SplitInputs.input x)⟩
  family := rfl
  submitted := rfl
  selected := rfl
  size := rfl
  source := Parity.holds (SplitInputs.input x) x.index.isLt (SplitInputs.pointer x h)
    (fun j _ => SplitInputs.read_bounded x j) x.kind h.clock h.capacity h.previous
  active := rfl
  reads := fun j bound => (SplitReads.parity (SplitInputs.input x) x.index.isLt
    (fun j _ => SplitInputs.read_bounded x j) j bound).trans (SplitViews.expected_input x j)
  addresses := SplitAddresses.parity x h
  invocation := rfl
  previous := fun i => (SplitClocks.parity_read x i).trans (congrArg clock (h.groups i.val i.isLt).symm)
  writes := SplitClocks.parity_write x h

noncomputable def theta (x : Split.Operands .thetaRho) (h : x.Admissible) : View x where
  native := SplitInputs.theta x h
  row := ⟨.thetaRho,ThetaFull.assignment (SplitInputs.input x)⟩
  family := rfl
  submitted := rfl
  selected := rfl
  size := rfl
  source := ThetaFull.holds (SplitInputs.input x) x.index.isLt (SplitInputs.pointer x h)
    (fun j _ => SplitInputs.read_bounded x j) x.kind h.clock (SplitInputs.theta_clocks x h)
  active := rfl
  reads := fun j bound => (SplitReads.theta (SplitInputs.input x) x.index.isLt
    (fun j _ => SplitInputs.read_bounded x j) j bound).trans (SplitViews.expected_input x j)
  addresses := SplitAddresses.theta x h
  invocation := rfl
  previous := fun i => (SplitClocks.theta_read x i).trans (congrArg clock (h.groups i.val i.isLt).symm)
  writes := SplitClocks.theta_write x h

noncomputable def chi (x : Split.Operands .chi5) (h : x.Admissible) : View x where
  native := SplitInputs.chi x h
  row := ⟨.chi5,ChiFull.assignment (SplitInputs.input x)⟩
  family := rfl
  submitted := rfl
  selected := rfl
  size := rfl
  source := ChiFull.holds (SplitInputs.input x) x.index.isLt (SplitInputs.pointer x h)
    (fun j _ => SplitInputs.read_bounded x j) x.kind h.clock (SplitInputs.chi_clocks x h)
  active := rfl
  reads := fun j bound => (SplitReads.chi (SplitInputs.input x) x.index.isLt
    (fun j _ => SplitInputs.read_bounded x j) j bound).trans (SplitViews.expected_input x j)
  addresses := SplitAddresses.chi x h
  invocation := rfl
  previous := fun i => (SplitClocks.chi_read x i).trans (congrArg clock (h.groups i.val i.isLt).symm)
  writes := SplitClocks.chi_write x h

end Airbender.Compiler.WorkerCompleteness.SplitComplete
