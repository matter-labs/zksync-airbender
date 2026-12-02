module
public import Proven.Blake2G.Construction.Completeness
public import Proven.NonVacuous.Blake2GSpan.Steps
public import Proven.Trace.Construction.WorkerSemantics

@[expose] public section
namespace Airbender.Blake2G.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
open NonVacuous.Blake2GSpan
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem word_ext {left right : Word} (low : left.lo = right.lo) (high : left.hi = right.hi) : left = right := by
  cases left
  cases right
  simp_all

def locations (x : RowInput) : Fin 9 → Cell := ![
  .register 10,ramCell x.statePointer x.controls[1],ramCell x.statePointer x.controls[2],
  ramCell x.statePointer x.controls[3],ramCell x.statePointer x.controls[4],.register 11,
  ramCell x.messagePointer x.controls[5],ramCell x.messagePointer x.controls[6],.register 12]

def values (x : RowInput) : Fin 9 → Word := ![
  x.statePointer,x.a,x.b,x.c,x.d,x.messagePointer,x.mx,x.my,⟨x.control,0⟩]

theorem locations_nonzero (x : RowInput) (i : Fin 9) : locations x i ≠ .register 0 := by
  fin_cases i <;> simp [locations,ramCell]

theorem controls_small (x : RowInput) :
    x.controls[1] < 16 ∧ x.controls[2] < 16 ∧ x.controls[3] < 16 ∧
    x.controls[4] < 16 ∧ x.controls[5] < 16 ∧ x.controls[6] < 16 := by
  obtain ⟨next,m,round,_,same⟩ := control_row x.control
  obtain ⟨_,small⟩ := lanes m
  obtain ⟨_,left,right⟩ := messages round m
  simp only [RowInput.controls,same,Vector.getElem_mk,List.getElem_toArray,
    List.getElem_cons_zero,List.getElem_cons_succ]
  exact ⟨small 0 (by decide),small 1 (by decide),small 2 (by decide),small 3 (by decide),left,right⟩

theorem read_clock (x : RowInput) (i : Fin 9) :
    (readToken (Construction.assignment x) importedConstraintsMemoryPorts[i.val]).time =
      Clock.encode (x.previous i) := by
  have fields := WorkerClock.previous_fields 83 9 x.invocation (predecessors x) (seed x).assignment
    i.val i.isLt (by decide)
  have same : Fin.ofNat 9 i.val = i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  simp only [predecessors,same] at fields
  have shape : importedConstraintsMemoryPorts[i.val].clock.previous = #v[83+3*i.val,83+3*i.val+1] := by
    fin_cases i <;> rfl
  simp only [readToken,rawPair,shape,Vector.getElem_mk,List.getElem_toArray,
    List.getElem_cons_zero,List.getElem_cons_succ,Construction.assignment,fields.1,fields.2.1,Clock.encode]

theorem read_word (x : RowInput) (valid : Valid x) (i : Fin 9) :
    (readToken (Construction.assignment x) importedConstraintsMemoryPorts[i.val]).word = values x i := by
  have sp := valid.operands.statePointer.1
  have mp := valid.operands.messagePointer.1
  have a := valid.operands.a
  have b := valid.operands.b
  have c := valid.operands.c
  have d := valid.operands.d
  have mx := valid.operands.mx
  have my := valid.operands.my
  have control := valid.operands.control
  simp only [seed,Word.Bounded,limbBase] at sp mp a b c d mx my control
  fin_cases i
  all_goals simp only [readToken,MemoryToken.word,MemoryPort.readCode,WordColumns.code,
    WordColumns.evaluate,importedConstraintsMemoryPorts,Vector.getElem_mk,List.getElem_toArray,
    List.getElem_cons_zero,List.getElem_cons_succ,Construction.assignment,WorkerClock.assignment,
    seed,RowInput.assignment,RowInput.column,Nat.unpair_pair,values,↓reduceIte]
  all_goals apply word_ext
  all_goals dsimp only [Word.lo,Word.hi]
  all_goals first | rfl | (apply ZMod.val_natCast_of_lt; unfold babyBearModulus; omega)

end Airbender.Blake2G.Construction.MemoryFrame
