module
public import Proven.Bigint.Construction.MemoryFrame

@[expose] public section
namespace Airbender.Bigint.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
open NonVacuous.Blake2RoundSpan (indirect_address)
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem destination_shape (i : Fin 8) :
    (importedConstraintsMemoryPorts[1+i.val]'(by change 1+i.val<19; omega)).address =
      .indirect ⟨10,i.val,#v[3,4],0,none,4*i.val,#v[5+4*i.val,6+4*i.val],some #v[7+4*i.val,8+4*i.val]⟩ := by
  fin_cases i <;> rfl

theorem source_shape (i : Fin 8) :
    (importedConstraintsMemoryPorts[10+i.val]'(by change 10+i.val<19; omega)).address =
      .indirect ⟨11,i.val,#v[37,38],0,none,4*i.val,#v[39+2*i.val,40+2*i.val],none⟩ := by
  fin_cases i <;> rfl

theorem read_address (args : Arguments) (valid : Valid args) (i : Fin 19) :
    (readToken (assignment args) importedConstraintsMemoryPorts[i.val]).address =
      (locations args i).addressCode := by
  have sp := Word.ofBitVec_bound args.destination
  have mp := Word.ofBitVec_bound args.sourcePointer
  obtain ⟨j,bound⟩ := i
  by_cases zero : j = 0
  · subst j; rfl
  by_cases destination : j < 9
  · obtain ⟨k,rfl⟩ : ∃ k, j = 1+k := ⟨j-1,by omega⟩
    have target : locations args ⟨1+k,bound⟩ = NonVacuous.Blake2GSpan.ramCell (Word.ofBitVec args.destination) k := by
      simp only [locations,ite_eq_right (by omega : 1+k ≠ 0),ite_eq_left destination]
      congr 1; omega
    change importedConstraintsMemoryPorts[1+k].address.code (assignment args) = _
    rw [destination_shape ⟨k,by omega⟩,target]
    exact indirect_address sp (by
      have alignment := valid.destination
      simp only [Word.ofBitVec,limbBase]
      omega) (destination_values args).1 (destination_values args).2
  by_cases eleven : j = 9
  · subst j; rfl
  by_cases sourceBlock : j < 18
  · obtain ⟨k,rfl⟩ : ∃ k, j = 10+k := ⟨j-10,by omega⟩
    have target : locations args ⟨10+k,bound⟩ = NonVacuous.Blake2GSpan.ramCell (Word.ofBitVec args.sourcePointer) k := by
      simp only [locations,ite_eq_right (by omega : 10+k ≠ 0),
        ite_eq_right (by omega : ¬10+k < 9),ite_eq_right (by omega : 10+k ≠ 9),ite_eq_left sourceBlock]
      congr 1; omega
    change importedConstraintsMemoryPorts[10+k].address.code (assignment args) = _
    rw [source_shape ⟨k,by omega⟩,target]
    exact indirect_address mp (by
      have alignment := valid.sourcePointer
      simp only [Word.ofBitVec,limbBase]
      omega) (source_pointer_values args).1 (source_pointer_values args).2
  have last : j = 18 := by omega
  subst j; rfl

theorem write_clock (args : Arguments) (valid : Valid args) (i : Fin 19) :
    ((⟨.bigint,assignment args⟩ : Delegation.Row babyBearModulus).writeToken
      importedConstraintsMemoryPorts[i.val]).time = Clock.encode (args.time+2) := by
  have noCarry := worker_no_carry args.time valid.invocation
  have shape : importedConstraintsMemoryPorts[i.val].clock.offset = 2 := by fin_cases i <;> rfl
  change (assignment args 1 + importedConstraintsMemoryPorts[i.val].clock.offset,
    assignment args 2) = Clock.encode (args.time+2)
  rw [shape,(invocation_values args).1,(invocation_values args).2]
  simp only [Clock.encode,noCarry.1,noCarry.2,Nat.cast_add,Nat.cast_ofNat]

end Airbender.Bigint.Construction.MemoryFrame
