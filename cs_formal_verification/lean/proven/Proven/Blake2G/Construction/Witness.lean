module
import all Mathlib.Data.List.Sort
public import Proven.Blake2G.Construction.Completeness
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Blake2G.Construction.Witness
set_option warningAsError true
set_option maxRecDepth 32768

def input : RowInput where
  control := 255
  statePointer := ⟨0,64⟩
  messagePointer := ⟨64,64⟩
  a := ⟨65535,65535⟩
  b := ⟨65535,65535⟩
  c := ⟨65535,65535⟩
  d := ⟨65535,65535⟩
  mx := ⟨65535,65535⟩
  my := ⟨65535,65535⟩
  invocation := 524289
  previous j := if j.val%2 = 0 then 524287 else 524288

theorem valid : Valid input := by
  constructor
  · constructor
    all_goals first | decide | (simp only [Arithmetic.Word.Bounded]; decide)
  · decide
  · decide
  · decide

/-- A complete native G row uses a nonzero high clock limb and both borrow values. -/
theorem native_row : ∃ cert : Compiler.WorkerCertificate,
    cert.family = .blakeG ∧ cert.assignment = assignment input ∧ cert.assignment 0 = 1 ∧
      cert.assignment 1 = 1 ∧ cert.assignment 2 = 1 ∧ cert.assignment 85 = 0 ∧ cert.assignment 88 = 1 := by
  refine ⟨native input valid,rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> kernel_rfl

end Airbender.Blake2G.Construction.Witness
