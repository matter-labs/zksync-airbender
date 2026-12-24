module
import all Mathlib.Data.List.Sort
public import Proven.Compiler.Proth120NativeCompleteness
public import Proven.Compiler.Proth120Lookups
public import Proven.Compiler.Proth120Decoder
public import Proven.Constraints
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.Completeness
open Compiler.Proth120Native
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The public rows contain the specified setup and decoder rows. This is the reverse
    inclusion to `PublicLookupRows`; neither direction assumes a circuit witness. -/
structure PublicRowsComplete {setup : Table F (fields 10)} {decode}
    (rows : PublicLookupRows setup decode) : Prop where
  pooled : ∀ v, setup.Contains #[] v → rows.generic v.toList
  decoder : ∀ v, decode v → rows.generic (v.toList ++ [46])

/-- Build the exact public relation from the setup and decoder. Their native
    discriminators must be disjoint: setup tags exclude 46 and decoder masks are nonzero. -/
def publicRows (setup : Table F (fields 10)) (decode : Vector F 9 → Prop)
    (setupTag : ∀ v, setup.Contains #[] v → v[9] ≠ 46)
    (decoderMask : ∀ v, decode v → v[8] ≠ 0) : PublicLookupRows setup decode where
  generic xs := (∃ v, xs = v.toList ∧ setup.Contains #[] v) ∨
    ∃ v, xs = v.toList ++ [46] ∧ decode v
  pooled := by
    intro v member zero
    rcases member with ⟨other, same, valid⟩ | ⟨other, same, valid⟩
    · obtain rfl := Vector.toList_inj.mp same
      exact valid
    · have mask := congrArg (fun xs : List F => xs[8]?) same
      have left : v.toList[8]? = some v[8] := List.getElem?_eq_getElem (by simp)
      have right : (other.toList ++ [46])[8]? = some other[8] := by simp
      rw [left, right, zero] at mask
      exact False.elim (decoderMask other valid (Option.some.inj mask).symm)
  decoder := by
    intro v member
    rcases member with ⟨other, same, valid⟩ | ⟨other, same, valid⟩
    · have tag := congrArg (fun xs : List F => xs[9]?) same
      have left : (v.toList ++ [46])[9]? = some (46 : F) := by simp
      have right : other.toList[9]? = some other[9] := List.getElem?_eq_getElem (by simp)
      rw [left, right] at tag
      exact False.elim (setupTag other valid (Option.some.inj tag).symm)
    · obtain rfl := Vector.toList_inj.mp (List.append_cancel_right same)
      exact valid

theorem publicRows_complete (setup : Table F (fields 10)) (decode : Vector F 9 → Prop)
    (setupTag : ∀ v, setup.Contains #[] v → v[9] ≠ 46)
    (decoderMask : ∀ v, decode v → v[8] ≠ 0) :
    PublicRowsComplete (publicRows setup decode setupTag decoderMask) where
  pooled v member := Or.inl ⟨v, rfl, member⟩
  decoder v member := Or.inr ⟨v, rfl, member⟩

private def order : Vector (Fin 29) 28 :=
  #v[0,1,2,3,4,5,6,7,8,9,10,11,28,12,21,23,24,25,26,27,13,14,15,16,17,18,19,22]

private noncomputable def nativeAt (i : Fin 29) : Query := nativeQueries[i.val]'i.isLt
private noncomputable def lookupAt (setup : Table F (fields 10)) (i : Fin 28) :=
  (FlatOperation.lookups (clockConstraints setup))[i.val]'i.isLt
private def tableFor (setup : Table F (fields 10)) (group : Nat) : RawTable F :=
  match group with
  | 0 => setup.toRaw | 1 => Verification.range16Table.toRaw
  | _ => Trace.timestampTable.toRaw

private theorem tables (setup : Table F (fields 10)) (i : Fin 28) :
    (lookupAt setup i).table = tableFor setup (nativeAt order[i]).group := by
  fin_cases i <;> rfl

private theorem bindings (setup : Table F (fields 10)) :
    (List.finRange 28).all (fun i =>
      let q := nativeAt order[i]
      q.enable.isNone && (q.group < 3) &&
        fieldsCheck nativeCoordinates nativeScalar placements (lookupAt setup i).entry.toList q.fields) = true := by
  kernel_rfl

private def sourceIndex (i : Fin 29) : Fin 28 :=
  ((List.finRange 28).find? (fun j => order[j] == i)).getD 0

private theorem covered (i : Fin 29) (other : i ≠ 20) : order[sourceIndex i] = i := by
  fin_cases i <;> first | contradiction | kernel_rfl

private def Matched (generic : List F → Prop) (group : Nat) (xs : List F) : Prop :=
  match group with
  | 0 => generic xs
  | 1 => ∃ x : Fin 65536, xs = [(x.val : F)]
  | 2 => ∃ x : Fin Trace.timestampBase, xs = [(x.val : F)]
  | _ => False

private theorem singleton (v : Vector F 1) : v = #v[v[0]] := by
  ext i hi
  have zero : i = 0 := by omega
  subst i
  rfl

private theorem raw_member {setup : Table F (fields 10)} {decode} {rows : PublicLookupRows setup decode}
    (complete : PublicRowsComplete rows) {group : Nat} (small : group < 3)
    {xs : List F} (member : ∃ v : Vector F (tableFor setup group).arity,
      xs = v.toList ∧ (tableFor setup group).Contains #[] v) :
    Matched rows.generic group xs := by
  have cases : group = 0 ∨ group = 1 ∨ group = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · change ∃ v : Vector F 10, xs = v.toList ∧ setup.toRaw.Contains #[] v at member
    obtain ⟨v, rfl, valid⟩ := member
    apply complete.pooled v
    simp only [Table.toRaw, Array.map_empty] at valid
    have identity : (@fromElements (fields 10) inferInstance F v) = v := rfl
    rw [identity] at valid
    exact valid
  · change ∃ v : Vector F 1, xs = v.toList ∧ Verification.range16Table.toRaw.Contains #[] v at member
    obtain ⟨v, same, x, value⟩ := member
    change ∃ x : Fin 65536, xs = [(x.val : F)]
    refine ⟨x, same.trans ?_⟩
    have one := singleton v
    rw [one] at value
    change v[0] = (x.val : F) at value
    rw [one, value]
    rfl
  · change ∃ v : Vector F 1, xs = v.toList ∧ Trace.timestampTable.toRaw.Contains #[] v at member
    obtain ⟨v, same, x, value⟩ := member
    change ∃ x : Fin Trace.timestampBase, xs = [(x.val : F)]
    refine ⟨x, same.trans ?_⟩
    have one := singleton v
    rw [one] at value
    change v[0] = (x.val : F) at value
    rw [one, value]
    rfl

private theorem ordinary_query {setup : Table F (fields 10)} {decode} {rows : PublicLookupRows setup decode}
    (complete : PublicRowsComplete rows) {logical : Nat → F}
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (clockConstraints setup))
    (i : Fin 28) :
    Matched rows.generic (nativeAt order[i]).group
      ((nativeAt order[i]).fields.map (value nativeScalar (physical logical))) := by
  have checked := List.all_eq_true.mp (bindings setup) i (List.mem_finRange _)
  obtain ⟨⟨_, small⟩, binding⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
  have agreement := fields_value binding (physical_agrees logical)
  apply raw_member complete (of_decide_eq_true small)
  rw [← agreement, ← tables setup i]
  refine ⟨(lookupAt setup i).entry.map (fun e => e.eval (Verification.environment logical)), ?_, ?_⟩
  · exact Vector.toList_map.symm
  · exact Verification.lookup_of_holds holds ⟨i.val, i.isLt⟩

private def sumExpr (es : List (Expression F)) : Expression F := es.foldr .add (.const 0)
private noncomputable def decoderExpressions : List (Expression F) :=
  let c := importedConstraintsDecoderColumns
  let pc := importedConstraintsTraceColumns.initialPC
  let v := fun i => Expression.var (F := F) ⟨i⟩
  let mask := sumExpr (List.ofFn fun i : Fin c.flags.size =>
    Expression.mul (.const ((2^i.val : Nat) : F)) (v c.flags[i]))
  [v pc[0], v pc[1], v c.rs1, v c.rs2, v c.rd, v c.immediate[0], v c.immediate[1],
   (c.funct3.map v).getD (.const 0), mask, .const 46]

private theorem decoder_values (logical : Nat → F) :
    (nativeAt 20).fields.map (value nativeScalar (physical logical)) =
      (Trace.nativeDecoderQuery importedConstraintsTraceColumns importedConstraintsDecoderColumns logical).toList ++ [46] := by
  have binding : fieldsCheck nativeCoordinates nativeScalar placements decoderExpressions (nativeAt 20).fields = true := by
    kernel_rfl
  rw [← fields_value binding (physical_agrees logical)]
  simp only [decoderExpressions, List.map_cons, List.map_nil, Expression.eval,
    Verification.environment, Trace.nativeDecoderQuery]
  rfl

/-- Construct every native range, pooled, clock and enabled decoder lookup from the
    corresponding structured row. All 29 native queries are covered. -/
theorem lookups {setup : Table F (fields 10)} {decode} {rows : PublicLookupRows setup decode}
    (complete : PublicRowsComplete rows) {logical : Nat → F}
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (clockConstraints setup))
    (decoded : logical importedConstraintsTraceColumns.execute ≠ 0 →
      decode (Trace.nativeDecoderQuery importedConstraintsTraceColumns importedConstraintsDecoderColumns logical)) :
    NativeLookupsMatched rows.generic (physical logical) := by
  intro q member enabled
  obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp member
  let i : Fin 29 := ⟨j, bound⟩
  change ((nativeAt i).enable.map (physical logical)).getD 1 ≠ 0 at enabled
  change match (nativeAt i).group with
    | 0 => rows.generic ((nativeAt i).fields.map (value nativeScalar (physical logical)))
    | 1 => ∃ x : Fin 65536, (nativeAt i).fields.map (value nativeScalar (physical logical)) = [(x.val : F)]
    | 2 => ∃ x : Fin Trace.timestampBase, (nativeAt i).fields.map (value nativeScalar (physical logical)) = [(x.val : F)]
    | _ => False
  by_cases decoder : i = 20
  · rw [decoder] at enabled ⊢
    change physical logical (.BaseLayerMemory 21) ≠ 0 at enabled
    rw [← physical_agrees logical (4, .BaseLayerMemory 21) (by decide +kernel)] at enabled
    change rows.generic ((nativeAt 20).fields.map (value nativeScalar (physical logical)))
    rw [decoder_values]
    exact complete.decoder _ (decoded enabled)
  · have h := ordinary_query complete holds (sourceIndex i)
    rw [covered i decoder] at h
    exact h

/-- Compiler completeness for the complete structured row, including exact uncompressed
    public lookup operands. Constructing a structured row from an RV step is a separate theorem. -/
theorem row {setup : Table F (fields 10)} {decode} {rows : PublicLookupRows setup decode}
    (complete : PublicRowsComplete rows) {logical : Nat → F}
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (clockConstraints setup))
    (decoded : logical importedConstraintsTraceColumns.execute ≠ 0 →
      decode (Trace.nativeDecoderQuery importedConstraintsTraceColumns importedConstraintsDecoderColumns logical)) :
    ∃ wires, NativeArithmetic wires logical ∧ NativeLookupsMatched rows.generic wires := by
  refine ⟨physical logical, arithmetic setup logical ?_, lookups complete holds decoded⟩
  exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp
    (Verification.holds_of_sublist holds (List.sublist_append_left _ _))).1

theorem row_complete {setup : Table F (fields 10)} {decode} {rows : PublicLookupRows setup decode}
    (complete : PublicRowsComplete rows) : Properties.Completeness
    (fun (logical : Nat → F) (_ : Unit) wires =>
      NativeArithmetic wires logical ∧ NativeLookupsMatched rows.generic wires)
    (fun logical _ =>
      FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (clockConstraints setup) ∧
      (logical importedConstraintsTraceColumns.execute ≠ 0 →
        decode (Trace.nativeDecoderQuery importedConstraintsTraceColumns importedConstraintsDecoderColumns logical))) := by
  intro logical _ ⟨holds, decoded⟩
  exact row complete holds decoded

end Airbender.UnifiedReduced.Proth120.Completeness
