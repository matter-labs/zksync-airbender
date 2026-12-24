module
public import Proven.Blake2Round.Construction.MemoryFrame

@[expose] public section
namespace Airbender.Blake2Round.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction NonVacuous.Blake2RoundSpan
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem pointer_values (x : RowInput) :
    Construction.assignment x 3 = (x.statePointer.lo : ZMod babyBearModulus) ∧
    Construction.assignment x 4 = (x.statePointer.hi : ZMod babyBearModulus) ∧
    Construction.assignment x 101 = (x.messagePointer.lo : ZMod babyBearModulus) ∧
    Construction.assignment x 102 = (x.messagePointer.hi : ZMod babyBearModulus) := ⟨rfl,rfl,rfl,rfl⟩

theorem read_address (x : RowInput) (valid : Valid x) (i : Fin 43) :
    (readToken (Construction.assignment x) importedConstraintsMemoryPorts[i.val]).address =
      (locations x i).addressCode := by
  have sp := valid.operands.statePointer
  have mp := valid.operands.messagePointer
  obtain ⟨s0,s1,m0,m1⟩ := pointer_values x
  obtain ⟨j,bound⟩ := i
  by_cases zero : j = 0
  · subst j; rfl
  by_cases state : j < 25
  · obtain ⟨k,rfl⟩ : ∃ k, j = 1+k := ⟨j-1,by omega⟩
    have shape := (port_state ⟨k,by omega⟩).2.2
    have target : locations x ⟨1+k,bound⟩ = NonVacuous.Blake2GSpan.ramCell x.statePointer k := by
      simp only [locations,ite_eq_right (by omega : 1+k ≠ 0),ite_eq_left state]
      congr 1; omega
    change importedConstraintsMemoryPorts[1+k].address.code (Construction.assignment x) = _
    rw [shape,target]
    exact indirect_address (base := x.statePointer) sp.1 (by
      have alignment := sp.2
      have low := sp.1.1
      simp only [seed,limbBase] at alignment low
      omega) s0 s1
  by_cases eleven : j = 25
  · subst j; rfl
  by_cases message : j < 42
  · obtain ⟨k,rfl⟩ : ∃ k, j = 26+k := ⟨j-26,by omega⟩
    have shape := (port_message ⟨k,by omega⟩).2.2
    have target : locations x ⟨26+k,bound⟩ = NonVacuous.Blake2GSpan.ramCell x.messagePointer k := by
      simp only [locations,ite_eq_right (by omega : 26+k ≠ 0),
        ite_eq_right (by omega : ¬26+k < 25),ite_eq_right (by omega : 26+k ≠ 25),ite_eq_left message]
      congr 1; omega
    change importedConstraintsMemoryPorts[26+k].address.code (Construction.assignment x) = _
    rw [shape,target]
    exact indirect_address (base := x.messagePointer) mp.1 (by
      have alignment := mp.2
      have low := mp.1.1
      simp only [seed,limbBase] at alignment low
      omega) m0 m1
  have last : j = 42 := by omega
  subst j; rfl

theorem write_clock (x : RowInput) (valid : Valid x) (i : Fin 43) :
    ((⟨.blakeRound,Construction.assignment x⟩ : Delegation.Row babyBearModulus).writeToken
      importedConstraintsMemoryPorts[i.val]).time = Clock.encode (x.invocation+2) := by
  have head := WorkerClock.invocation 632 43 x.invocation (predecessors x) (seed x).assignment
  have noCarry := WorkerClock.no_carry x.invocation valid.aligned
  have shape : importedConstraintsMemoryPorts[i.val].clock.offset = 2 := by fin_cases i <;> rfl
  change (Construction.assignment x 1 + importedConstraintsMemoryPorts[i.val].clock.offset,
    Construction.assignment x 2) = Clock.encode (x.invocation+2)
  dsimp only [Construction.assignment]
  rw [shape,head.1,head.2]
  simp only [Clock.encode,noCarry.1,noCarry.2,Nat.cast_add,Nat.cast_ofNat]

end Airbender.Blake2Round.Construction.MemoryFrame
