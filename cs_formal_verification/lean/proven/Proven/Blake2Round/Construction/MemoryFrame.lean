module
public import Proven.Blake2Round.Construction.Completeness
public import Proven.NonVacuous.Blake2RoundSpan.Ports
public import Proven.Blake2G.Construction.MemoryFrame
public import Proven.Trace.Construction.WorkerTokenBinding

@[expose] public section
namespace Airbender.Blake2Round.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
open NonVacuous.Blake2GSpan (ramCell)
open NonVacuous.Blake2RoundSpan
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def locations (x : RowInput) (i : Fin 43) : Cell :=
  if i.val = 0 then .register 10
  else if i.val < 25 then ramCell x.statePointer (i.val-1)
  else if i.val = 25 then .register 11
  else if i.val < 42 then ramCell x.messagePointer (i.val-26)
  else .register 12

def values (x : RowInput) (i : Fin 43) : Word :=
  if i.val = 0 then x.statePointer
  else if i.val < 9 then x.state (i.val-1)
  else if i.val < 25 then x.extended (i.val-9)
  else if i.val = 25 then x.messagePointer
  else if i.val < 42 then x.message (i.val-26)
  else ⟨0,x.control⟩

theorem locations_nonzero (x : RowInput) (i : Fin 43) : locations x i ≠ .register 0 := by
  fin_cases i <;> simp [locations,ramCell]

theorem values_bounded (x : RowInput) (valid : Valid x) (i : Fin 43) : (values x i).Bounded := by
  unfold values
  split_ifs with zero state extended pointer message
  · exact valid.operands.statePointer.1
  · exact valid.operands.state _ (by omega)
  · exact valid.operands.extended _ (by omega)
  · exact valid.operands.messagePointer.1
  · exact valid.operands.message _ (by omega)
  · have round := x.round.isLt
    have flags := x.flags.isLt
    have power : 2^x.round.val ≤ 512 := Nat.pow_le_pow_right (n := 2) (by decide) (show x.round.val ≤ 9 by omega)
    change 0 < 65536 ∧ x.flags.val + 8*2^x.round.val < 65536
    omega

theorem read_clock (x : RowInput) (i : Fin 43) :
    (readToken (Construction.assignment x) importedConstraintsMemoryPorts[i.val]).time =
      Clock.encode (x.previous i.val) := by
  have fields := WorkerClock.previous_fields 632 43 x.invocation (predecessors x) (seed x).assignment
    i.val i.isLt (by decide)
  have shape := congrArg TimestampPort.previous (port_clock i)
  rw [show 633+3*i.val = 632+3*i.val+1 by omega] at shape
  simp only [readToken,rawPair,shape,Vector.getElem_mk,List.getElem_toArray,
    List.getElem_cons_zero,List.getElem_cons_succ,Construction.assignment,predecessors,
    fields.1,fields.2.1,Clock.encode]

theorem read_word (x : RowInput) (valid : Valid x) (i : Fin 43) :
    (readToken (Construction.assignment x) importedConstraintsMemoryPorts[i.val]).word = values x i := by
  have bounded := values_bounded x valid i
  fin_cases i
  all_goals simp only [values,↓reduceIte,Word.Bounded,limbBase] at bounded
  all_goals simp only [readToken,MemoryToken.word,MemoryPort.readCode,WordColumns.code,
    WordColumns.evaluate,importedConstraintsMemoryPorts,Vector.getElem_mk,List.getElem_toArray,
    List.getElem_cons_zero,List.getElem_cons_succ,Construction.assignment,WorkerClock.assignment,
    seed,RowInput.assignment,RowInput.column,RowInput.portLimb,RowInput.limb,Nat.unpair_pair,values,↓reduceIte]
  all_goals simp only [RowInput.control] at bounded ⊢
  all_goals norm_num only [ite_true,ite_false] at bounded ⊢
  all_goals apply Blake2G.Construction.MemoryFrame.word_ext
  all_goals dsimp only [Word.lo,Word.hi]
  all_goals first | rfl | (apply ZMod.val_natCast_of_lt; unfold babyBearModulus; omega)


end Airbender.Blake2Round.Construction.MemoryFrame
