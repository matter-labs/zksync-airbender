module
public import Proven.UnifiedReduced.Proth120.PaddingWitness
import all Init.Data.Range.Basic

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120
open Trace PaddingBoundary PaddingBoundary.Proofs Compiler.NativeMemory
set_option warningAsError true
set_option maxRecDepth 32768

private def zeroQuery : List F := (Vector.replicate 10 (0 : F)).toList

private noncomputable def paddingCheck (physical : GKRAddress → F) (q : Compiler.Proth120Native.Query) : Bool :=
  (q.enable.map physical).getD 1 == 0 ||
    (let xs := q.fields.map (Compiler.Proth120Native.value nativeScalar physical)
     match q.group, xs with
     | 0, _ => xs == zeroQuery
     | 1, [x] => x.val < 65536
     | 2, [x] => x.val < timestampBase
     | _, _ => false)

private theorem padding_matched : NativeLookupsMatched (fun xs => xs = zeroQuery)
    (Witness.physicalFor Witness.paddingAssignment) := by
  have checked : nativeQueries.all (paddingCheck (Witness.physicalFor Witness.paddingAssignment)) = true := by
    kernel_rfl
  intro q member enabled
  have valid := List.all_eq_true.mp checked q member
  simp only [paddingCheck, Bool.or_eq_true, beq_iff_eq, enabled, false_or] at valid
  generalize q.fields.map (Compiler.Proth120Native.value nativeScalar (Witness.physicalFor Witness.paddingAssignment)) = xs at valid ⊢
  dsimp only at valid ⊢
  generalize q.group = group at valid ⊢
  split at valid
  · simpa only [beq_iff_eq] using valid
  · exact ⟨⟨_, of_decide_eq_true valid⟩, congrArg (fun (y : F) => [y]) (ZMod.natCast_zmod_val _).symm⟩
  · exact ⟨⟨_, of_decide_eq_true valid⟩, congrArg (fun (y : F) => [y]) (ZMod.natCast_zmod_val _).symm⟩
  · cases valid

private noncomputable def padding_public (initial : RV.State) (decode : Vector F 9 → Prop) :
    PublicLookupRows (tableWith (ROM.wordsRV initial)) decode where
  generic xs := xs = zeroQuery
  pooled := by
    intro v member _
    obtain rfl := Vector.toList_inj.mp member
    exact ⟨⟨0, by decide⟩, by kernel_rfl⟩
  decoder := by
    intro v member
    have last := congrArg List.getLast? member
    have bad : (46 : F) = 0 := by simpa [zeroQuery, Vector.toList_replicate] using last
    exact False.elim ((by decide +kernel : (46 : F) ≠ 0) bad)

private theorem padding_evidence (trace : WrapTrace) (initial : RV.State)
    (setup : trace.rom = tableWith (ROM.wordsRV initial)) : NativeRowEvidence trace initial Witness.paddingRow := by
  let rows := padding_public initial (PublicDecode {initial with pc := Witness.paddingRow.start.word.toBitVec} (isRead Witness.paddingRow))
  unfold NativeRowEvidence
  rw [setup]
  refine ⟨rows, Witness.physicalFor Witness.paddingAssignment,
    Witness.arithmetic_of_checks _ (by kernel_rfl) (by kernel_rfl), padding_matched⟩

theorem NativeTraceInputs.active_eq {trace initial cells} (inputs : NativeTraceInputs trace initial cells) :
    active trace = trace := by
  have selected : trace.rows.filter (fun r => decide (r.assignment r.columns.execute = 1)) = trace.rows := by
    apply List.filter_eq_self.mpr
    intro r member
    exact decide_eq_true (inputs.rows r member).2.2.1
  unfold active
  rw [selected]

theorem NativeTraceInputs.padded {trace initial cells} (inputs : NativeTraceInputs trace initial cells) :
    PaddedInputs trace initial cells := by
  refine ⟨inputs.active_eq.symm ▸ inputs.toTraceBoundary, ?_, ?_⟩
  · have selected : ∀ r ∈ trace.rows, r.assignment r.columns.execute = 1 := fun r mem => (inputs.rows r mem).2.2.1
    have matched := inputs.permutation.map some
    simpa only [maskedTokens, contributions_selected _ _ _ selected, flatMap_values,
      WrapPermutation, List.map_append, List.map_cons, List.map_map, Function.comp_def] using matched
  · intro r member
    obtain ⟨lo, hi, _, evidence⟩ := inputs.rows r member
    exact ⟨fun _ => ⟨lo,hi⟩, evidence⟩

theorem PaddedInputs.prepend {trace initial cells} (inputs : PaddedInputs trace initial cells) :
    PaddedInputs {trace with rows := Witness.paddingRow :: trace.rows} initial cells := by
  have zero : Witness.paddingAssignment Witness.paddingRow.columns.execute = 0 := rfl
  have off : decide (Witness.paddingAssignment Witness.paddingRow.columns.execute = 1) = false := by decide +kernel
  have project : active {trace with rows := Witness.paddingRow :: trace.rows} = active trace := by
    simp only [active, List.filter_cons, off, Bool.false_eq_true, ite_false]
  refine ⟨project.symm ▸ inputs.toTraceBoundary, ?_, ?_⟩
  · let sides (state : PCState.State proth120Modulus) (boundary : List (MemoryToken proth120Modulus))
        (pc : Row proth120Modulus Kind → PCState.State proth120Modulus) :=
      some (stateToken state) :: contributions trace.rows (fun r => r.assignment r.columns.execute) (fun r => [stateToken (pc r)]) ++ boundary.map some
    have grouped :
        (sides trace.initial trace.initialMemory Row.finish ++
          contributions trace.rows (fun r => r.assignment r.columns.execute) Row.writes).Perm
        (sides trace.terminal trace.terminalMemory Row.start ++
          contributions trace.rows (fun r => r.assignment r.columns.execute) Row.reads) := by
      simpa only [sides, maskedTokens, List.cons_append, List.append_assoc] using inputs.permutation
    have identities := insert_identities (a := sides trace.initial trace.initialMemory Row.finish)
      (b := contributions trace.rows (fun r => r.assignment r.columns.execute) Row.writes)
      (c := sides trace.terminal trace.terminalMemory Row.start)
      (d := contributions trace.rows (fun r => r.assignment r.columns.execute) Row.reads) grouped
      (Witness.paddingRow.ports.toList.map fun _ => (none : Option (MemoryToken proth120Modulus)))
    have reordered := ((List.Perm.swap _ _ _).trans (List.Perm.cons none identities)).trans (List.Perm.swap _ _ _)
    simpa only [maskedTokens, contributions, List.flatMap_cons, List.map_singleton,
      Row.writes, Row.reads, List.map_map, Function.comp_def, zero, contribution_zero,
      List.singleton_append, sides, List.cons_append, List.append_eq, List.append_assoc, List.nil_append] using reordered
  · intro r member
    rcases List.mem_cons.mp member with rfl | member
    · refine ⟨fun selected => False.elim ((by decide : (0 : F) ≠ 1) (zero ▸ selected)), ?_⟩
      exact padding_evidence _ _ (inputs.setup)
    · exact inputs.rows r member

noncomputable def pad (trace : WrapTrace) (count : Nat) : WrapTrace :=
  {trace with rows := List.replicate count Witness.paddingRow ++ trace.rows}

theorem PaddedInputs.pad {trace initial cells} (inputs : PaddedInputs trace initial cells) (count : Nat) :
    PaddedInputs (Proth120.pad trace count) initial cells := by
  induction count with
  | zero => simpa [Proth120.pad] using inputs
  | succ count ih => simpa [Proth120.pad, List.replicate_succ, List.cons_append] using ih.prepend

theorem active_pad (trace : WrapTrace) (count : Nat) : active (pad trace count) = active trace := by
  have off : decide (Witness.paddingAssignment Witness.paddingRow.columns.execute = 1) = false := by decide +kernel
  simp only [active, pad, List.filter_append, List.filter_replicate, off, Bool.false_eq_true, ite_false, List.nil_append]

theorem pad_length (trace : WrapTrace) (count : Nat) : (pad trace count).rows.length = count + trace.rows.length := by
  simp [pad]

end Airbender.UnifiedReduced.Proth120
