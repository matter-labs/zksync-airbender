module
import all Mathlib.Data.List.Sort
public import Proven.Blake2Round.Construction.Completeness
public import Proven.NonVacuous.Blake2RoundSpan.FlagsWitness
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.Blake2Round.Construction.Witness
set_option warningAsError true
set_option maxRecDepth 32768

def input (flags : Fin 8) (round : Fin 10) : RowInput :=
  {NonVacuous.Blake2RoundSpan.FlagsWitness.input flags round with
    invocation := 524289
    previous := fun j => if j%2 = 0 then 524287 else 524288}

theorem seed_input (flags : Fin 8) (round : Fin 10) :
    seed (input flags round) = NonVacuous.Blake2RoundSpan.FlagsWitness.input flags round := rfl

theorem valid (flags : Fin 8) (round : Fin 10) : Valid (input flags round) := by
  constructor
  · rw [seed_input]
    exact NonVacuous.Blake2RoundSpan.FlagsWitness.valid flags round
  · change 524289%4 = 1; decide
  · change 524289+2 < 524288*524288; decide
  · intro j inside
    change (if j%2 = 0 then 524287 else 524288) < 524291
    split <;> decide

/-- All 80 round/flag combinations admit full native rows with a nonzero high
    clock limb, different predecessor high limbs and both borrow values. -/
theorem native_row (flags : Fin 8) (round : Fin 10) : ∃ cert : Compiler.WorkerCertificate,
    cert.family = .blakeRound ∧ cert.assignment = assignment (input flags round) ∧ cert.assignment 0 = 1 ∧
      cert.assignment 1 = 1 ∧ cert.assignment 2 = 1 ∧ cert.assignment 634 = 0 ∧ cert.assignment 637 = 1 := by
  refine ⟨native _ (valid flags round),rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> kernel_rfl

end Airbender.Blake2Round.Construction.Witness
