module
public import Proven.Blake2G.Construction.MemoryFrame

@[expose] public section
namespace Airbender.Blake2G.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction NonVacuous.Blake2GSpan
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem read_address (x : RowInput) (valid : Valid x) (i : Fin 9) :
    (readToken (Construction.assignment x) importedConstraintsMemoryPorts[i.val]).address =
      (locations x i).addressCode := by
  have sp := valid.operands.statePointer
  have mp := valid.operands.messagePointer
  have small := controls_small x
  simp only [seed,Word.Bounded,limbBase] at sp mp
  fin_cases i
  · rfl
  · exact indirect_code sp.1 (by omega) rfl
  · exact indirect_code sp.1 (by omega) rfl
  · exact indirect_code sp.1 (by omega) rfl
  · exact indirect_code sp.1 (by omega) rfl
  · rfl
  · exact indirect_code mp.1 (by omega) rfl
  · exact indirect_code mp.1 (by omega) rfl
  · rfl

theorem write_clock (x : RowInput) (valid : Valid x) (i : Fin 9) :
    ((⟨.blakeG,Construction.assignment x⟩ : Delegation.Row babyBearModulus).writeToken
      importedConstraintsMemoryPorts[i.val]).time = Clock.encode (x.invocation+2) := by
  have head := WorkerClock.invocation 83 9 x.invocation (predecessors x) (seed x).assignment
  have noCarry := WorkerClock.no_carry x.invocation valid.aligned
  have shape : importedConstraintsMemoryPorts[i.val].clock.offset = 2 := by fin_cases i <;> rfl
  change (Construction.assignment x 1 + importedConstraintsMemoryPorts[i.val].clock.offset,
    Construction.assignment x 2) = Clock.encode (x.invocation+2)
  dsimp only [Construction.assignment]
  rw [shape,head.1,head.2]
  simp only [Clock.encode,noCarry.1,noCarry.2,Nat.cast_add,Nat.cast_ofNat]

end Airbender.Blake2G.Construction.MemoryFrame
