module
public import Proven.Bigint.Construction.Native
public import Proven.Blake2G.Construction.MemoryFrame
public import Proven.NonVacuous.Blake2RoundSpan.Ports
public import Proven.Trace.Construction.WorkerTokenBinding

@[expose] public section
namespace Airbender.Bigint.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
open NonVacuous.Blake2GSpan (ramCell)
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def control (operation : Operation) (carry : Bool) : Nat := 2^operation.index+64*carry.toNat

theorem control_bound (operation : Operation) (carry : Bool) : control operation carry < 256 := by
  cases operation <;> cases carry <;> decide

def locations (args : Arguments) (i : Fin 19) : Cell :=
  if i.val = 0 then .register 10
  else if i.val < 9 then ramCell (Word.ofBitVec args.destination) (i.val-1)
  else if i.val = 9 then .register 11
  else if i.val < 18 then ramCell (Word.ofBitVec args.sourcePointer) (i.val-10)
  else .register 12

def values (args : Arguments) (i : Fin 19) : Word :=
  if i.val = 0 then Word.ofBitVec args.destination
  else if i.val < 9 then ⟨left args (Fin.ofNat 16 (2*(i.val-1))),left args (Fin.ofNat 16 (2*(i.val-1)+1))⟩
  else if i.val = 9 then Word.ofBitVec args.sourcePointer
  else if i.val < 18 then ⟨right args (Fin.ofNat 16 (2*(i.val-10))),right args (Fin.ofNat 16 (2*(i.val-10)+1))⟩
  else ⟨control args.operation args.carry,0⟩

theorem locations_nonzero (args : Arguments) (i : Fin 19) : locations args i ≠ .register 0 := by
  fin_cases i <;> simp [locations,ramCell]

theorem values_bounded (args : Arguments) (i : Fin 19) : (values args i).Bounded := by
  unfold values
  split_ifs
  · exact Word.ofBitVec_bound _
  · exact ⟨(args.left _).isLt,(args.left _).isLt⟩
  · exact Word.ofBitVec_bound _
  · exact ⟨(args.right _).isLt,(args.right _).isLt⟩
  · exact ⟨lt_trans (control_bound _ _) (by decide),by change 0<65536; decide⟩

theorem read_clock (args : Arguments) (i : Fin 19) :
    (readToken (assignment args) importedConstraintsMemoryPorts[i.val]).time =
      Clock.encode (args.previous i) := by
  have fields := previous_values args i
  rw [show 217+3*i.val = 216+3*i.val+1 by omega] at fields
  have shape : importedConstraintsMemoryPorts[i.val].clock.previous = #v[216+3*i.val,216+3*i.val+1] := by
    fin_cases i <;> rfl
  simp only [readToken,rawPair,shape,Vector.getElem_mk,List.getElem_toArray,
    List.getElem_cons_zero,List.getElem_cons_succ,fields.1,fields.2.1,Clock.encode]

theorem read_word (args : Arguments) (i : Fin 19) :
    (readToken (assignment args) importedConstraintsMemoryPorts[i.val]).word = values args i := by
  have bounded := values_bounded args i
  fin_cases i
  all_goals simp only [readToken,MemoryToken.word,MemoryPort.readCode,WordColumns.code,
    WordColumns.evaluate,importedConstraintsMemoryPorts,Vector.getElem_mk,List.getElem_toArray,
    List.getElem_cons_zero,List.getElem_cons_succ,assignment,column,Nat.unpair_pair,values,
    control,Word.ofBitVec,Word.Bounded,limbBase,↓reduceIte] at bounded ⊢
  all_goals norm_num only [ite_true,ite_false] at bounded ⊢
  all_goals apply Blake2G.Construction.MemoryFrame.word_ext
  all_goals dsimp only [Word.lo,Word.hi]
  all_goals first | rfl | (apply ZMod.val_natCast_of_lt; unfold babyBearModulus; omega)


end Airbender.Bigint.Construction.MemoryFrame
