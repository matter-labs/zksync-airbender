module
public import Proven.Compiler.LegacyCompleteness.Native
public import Proven.NonVacuous.KeccakSpan.Next
public import Proven.Keccak.NativeExecution

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
open NativeArithmetic Arithmetic Trace NonVacuous NonVacuous.KeccakSpan WorkerCompleteness
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def input (x : Operands) : RowInput :=
  ⟨x.state,Word.ofBitVec x.pointer,
    fun lane limb => (x.limbs (Fin.ofNat 6 lane))[limb%4],x.previous,x.invocation⟩

theorem input_reads (x : Operands) (h : x.Admissible) :
    ∀ lane < 6, ∀ j < 4, (input x).read lane j < 65536 := by
  intro lane _ j _
  exact h.limbs (Fin.ofNat 6 lane) ⟨j%4,by omega⟩

theorem input_pointer (x : Operands) (h : x.Admissible) :
    (input x).pointer.lo < 65536 ∧ (input x).pointer.hi < 65536 ∧ (input x).pointer.lo%256 = 0 := by
  have bounded := Word.ofBitVec_bound x.pointer
  refine ⟨bounded.1,bounded.2,?_⟩
  change (x.pointer.toNat%65536)%256 = 0
  have := h.pointer
  omega

def fieldWord (word : Word) : Word := ⟨(word.lo : F).val,(word.hi : F).val⟩

theorem fieldWord_eq (word : Word) (bounded : word.Bounded) : fieldWord word = word := by
  unfold fieldWord
  rw [ZMod.val_natCast_of_lt (lt_trans bounded.1 (by decide : limbBase < babyBearModulus)),
    ZMod.val_natCast_of_lt (lt_trans bounded.2 (by decide : limbBase < babyBearModulus))]

theorem expected_bounded (x : Operands) (h : x.Admissible) (port : Nat) : (x.read port).Bounded := by
  unfold Operands.read
  split_ifs
  · exact ⟨(by have bounded : x.state.packed < 2048 := KeccakSpan.packed_lt (input x); change x.state.packed < 65536; omega),by change 0 < 65536; decide⟩
  · exact Word.ofBitVec_bound x.pointer
  · exact ⟨h.limbs _ ⟨2*((port-2)%2),by omega⟩,h.limbs _ ⟨2*((port-2)%2)+1,by omega⟩⟩

theorem reads (x : Operands) (h : x.Admissible) (i : Fin 14) :
    (⟨.keccak,Clock.assignment (input x)⟩ : Delegation.Row babyBearModulus).readWord i = x.read i.val := by
  fin_cases i
  all_goals simp only [Delegation.Row.readWord,readToken,MemoryToken.word,MemoryPort.readCode,WordColumns.code,WordColumns.evaluate,Nat.unpair_pair]
  · change fieldWord (x.read 0) = x.read 0
    exact fieldWord_eq _ (expected_bounded x h 0)
  · change fieldWord (x.read 1) = x.read 1
    exact fieldWord_eq _ (expected_bounded x h 1)
  · change fieldWord (x.read 2) = x.read 2
    exact fieldWord_eq _ (expected_bounded x h 2)
  · change fieldWord (x.read 3) = x.read 3
    exact fieldWord_eq _ (expected_bounded x h 3)
  · change fieldWord (x.read 4) = x.read 4
    exact fieldWord_eq _ (expected_bounded x h 4)
  · change fieldWord (x.read 5) = x.read 5
    exact fieldWord_eq _ (expected_bounded x h 5)
  · change fieldWord (x.read 6) = x.read 6
    exact fieldWord_eq _ (expected_bounded x h 6)
  · change fieldWord (x.read 7) = x.read 7
    exact fieldWord_eq _ (expected_bounded x h 7)
  · change fieldWord (x.read 8) = x.read 8
    exact fieldWord_eq _ (expected_bounded x h 8)
  · change fieldWord (x.read 9) = x.read 9
    exact fieldWord_eq _ (expected_bounded x h 9)
  · change fieldWord (x.read 10) = x.read 10
    exact fieldWord_eq _ (expected_bounded x h 10)
  · change fieldWord (x.read 11) = x.read 11
    exact fieldWord_eq _ (expected_bounded x h 11)
  · change fieldWord (x.read 12) = x.read 12
    exact fieldWord_eq _ (expected_bounded x h 12)
  · change fieldWord (x.read 13) = x.read 13
    exact fieldWord_eq _ (expected_bounded x h 13)

theorem write_bounds (x : Operands) (h : x.Admissible) (i : Fin 14) :
    let row : Delegation.Row babyBearModulus := ⟨.keccak,Clock.assignment (input x)⟩
    (row.writeToken row.ports[i.val]).word.Bounded := by
  have valid : (Clock.baseline (input x)).Valid :=
    ⟨input_reads x h,input_pointer x h,(by intro j _; change 0 < 3; decide),rfl,by change 3 < 524288; decide⟩
  fin_cases i
  all_goals simp only [Delegation.Row.writeToken,MemoryToken.word,MemoryPort.writeCode,WordColumns.code,WordColumns.evaluate,Nat.unpair_pair]
  · change (fieldWord ⟨x.state.nextPacked,0⟩).Bounded
    have bound : (Word.mk x.state.nextPacked 0).Bounded := ⟨KeccakSpan.next_lt _,by change 0 < 65536; decide⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord (Word.ofBitVec x.pointer)).Bounded
    rw [fieldWord_eq _ (Word.ofBitVec_bound x.pointer)]
    exact Word.ofBitVec_bound x.pointer
  · change (fieldWord ⟨(Clock.baseline (input x)).written 0 0,(Clock.baseline (input x)).written 0 1⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 0 0) ((Clock.baseline (input x)).written 0 1)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 0 2,(Clock.baseline (input x)).written 0 3⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 0 2) ((Clock.baseline (input x)).written 0 3)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 1 0,(Clock.baseline (input x)).written 1 1⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 1 0) ((Clock.baseline (input x)).written 1 1)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 1 2,(Clock.baseline (input x)).written 1 3⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 1 2) ((Clock.baseline (input x)).written 1 3)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 2 0,(Clock.baseline (input x)).written 2 1⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 2 0) ((Clock.baseline (input x)).written 2 1)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 2 2,(Clock.baseline (input x)).written 2 3⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 2 2) ((Clock.baseline (input x)).written 2 3)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 3 0,(Clock.baseline (input x)).written 3 1⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 3 0) ((Clock.baseline (input x)).written 3 1)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 3 2,(Clock.baseline (input x)).written 3 3⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 3 2) ((Clock.baseline (input x)).written 3 3)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 4 0,(Clock.baseline (input x)).written 4 1⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 4 0) ((Clock.baseline (input x)).written 4 1)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 4 2,(Clock.baseline (input x)).written 4 3⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 4 2) ((Clock.baseline (input x)).written 4 3)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 5 0,(Clock.baseline (input x)).written 5 1⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 5 0) ((Clock.baseline (input x)).written 5 1)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound
  · change (fieldWord ⟨(Clock.baseline (input x)).written 5 2,(Clock.baseline (input x)).written 5 3⟩).Bounded
    have bound : (Word.mk ((Clock.baseline (input x)).written 5 2) ((Clock.baseline (input x)).written 5 3)).Bounded :=
      ⟨RowInput.written_lt valid (by decide) (by decide),RowInput.written_lt valid (by decide) (by decide)⟩
    rw [fieldWord_eq _ bound]
    exact bound

end Airbender.Compiler.LegacyCompleteness
