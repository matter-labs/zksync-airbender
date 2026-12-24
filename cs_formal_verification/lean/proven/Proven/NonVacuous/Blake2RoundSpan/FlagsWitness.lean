module
public import Proven.Compiler.WorkerWitnesses.Parameterized

@[expose] public section
namespace Airbender.NonVacuous.Blake2RoundSpan.FlagsWitness
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Maximal words exercise all modes and all ten positions, including both
    finalization positions of the reduced mode. -/
def input (flags : Fin 8) (round : Fin 10) : RowInput where
  round := round
  flags := flags
  statePointer := ⟨0,64⟩
  messagePointer := ⟨128,64⟩
  state _ := ⟨65535,65535⟩
  extended _ := ⟨65535,65535⟩
  message _ := ⟨65535,65535⟩
  previous _ := 0
  invocation := 1

theorem valid (flags : Fin 8) (round : Fin 10) : (input flags round).Valid := by
  constructor
  · change Arithmetic.Word.Bounded ⟨0,64⟩ ∧ 0 % 128 = 0
    norm_num [Arithmetic.Word.Bounded, Arithmetic.limbBase]
  · change Arithmetic.Word.Bounded ⟨128,64⟩ ∧ 128 % 64 = 0
    norm_num [Arithmetic.Word.Bounded, Arithmetic.limbBase]
  · intro i bound
    change Arithmetic.Word.Bounded ⟨65535,65535⟩
    norm_num [Arithmetic.Word.Bounded, Arithmetic.limbBase]
  · intro i bound
    change Arithmetic.Word.Bounded ⟨65535,65535⟩
    norm_num [Arithmetic.Word.Bounded, Arithmetic.limbBase]
  · intro i bound
    change Arithmetic.Word.Bounded ⟨65535,65535⟩
    norm_num [Arithmetic.Word.Bounded, Arithmetic.limbBase]
  · intro i bound
    change 0 < 1 + 2
    decide
  · change 1 % 4 = 1
    decide
  · change 1 + 2 < Trace.timestampBase
    decide

/-- Every control mode and round position has an active native certificate. -/
theorem native_row (flags : Fin 8) (round : Fin 10) :
    ∃ row : Compiler.WorkerCertificate, row.family = .blakeRound ∧
      row.assignment = (input flags round).assignment ∧ row.assignment 0 = 1 := by
  exact ⟨Compiler.WorkerWitnesses.Parameterized.blakeRound _ (valid flags round), rfl, rfl, rfl⟩

end Airbender.NonVacuous.Blake2RoundSpan.FlagsWitness
