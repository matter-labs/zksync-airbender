module
public import Proven.Compiler.FieldScope
public import Proven.Compiler.Proth120NativeCompleteness
public import Proven.Final.Circuits.UnifiedReduced.Proth120Native
public import Human.Trace.UnifiedReduced.Proth120NativeTrace
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.UnifiedReduced.Proth120.Inline
open Trace Compiler Compiler.Proth120Native
set_option warningAsError true
set_option maxRecDepth 32768

/-- Inline teardown columns are independent inputs beyond the CPU row's columns. -/
def assignment (base extra : Nat → F) (column : Nat) : F :=
  if column < 126 then base column else extra column

def row (base : Row proth120Modulus Kind) (extra : Nat → F) : Row proth120Modulus Kind :=
  ⟨base.family, assignment base.assignment extra⟩

private def order : Vector (Fin 29) 28 :=
  #v[0,1,2,3,4,5,6,7,8,9,10,11,28,12,21,23,24,25,26,27,13,14,15,16,17,18,19,22]

private def lookupIndex (i : Fin 29) : Fin 28 :=
  ((List.finRange 28).find? (fun j => order[j] == i)).getD 0

private def sumExpr (es : List (Expression F)) : Expression F := es.foldr .add (.const 0)

private noncomputable def decoderExpressions : List (Expression F) :=
  let c := importedConstraintsDecoderColumns
  let pc := importedConstraintsTraceColumns.initialPC
  let v := fun i => Expression.var (F := F) ⟨i⟩
  let mask := sumExpr (List.ofFn fun i : Fin c.flags.size =>
    Expression.mul (.const ((2^i.val : Nat) : F)) (v c.flags[i]))
  [v pc[0], v pc[1], v c.rs1, v c.rs2, v c.rd, v c.immediate[0], v c.immediate[1],
   (c.funct3.map v).getD (.const 0), mask, .const 46]

private noncomputable def expressions (i : Fin 29) : List (Expression F) :=
  if i = 20 then decoderExpressions else
    let setup := tableWith (fun _ => 0)
    (FlatOperation.lookups (clockConstraints setup))[lookupIndex i].entry.toList

private theorem checked : (List.finRange 29).all (fun i =>
    fieldsCheck nativeCoordinates nativeScalar placements (expressions i) nativeQueries[i.val].fields &&
      (expressions i).all (FieldScope.expressionScope 126)) = true := by
  kernel_rfl

private theorem equation_scope (setup : Table F (fields 10)) :
    (FlatOperation.constraints (importedConstraints setup)).all (FieldScope.expressionScope 126) = true := by
  kernel_rfl

private theorem fields_same {physical nextPhysical : GKRAddress → F} {base extra : Nat → F}
    (old : NativeArithmetic physical base) (next : NativeArithmetic nextPhysical (assignment base extra))
    (i : Fin 29) :
    nativeQueries[i.val].fields.map (value nativeScalar physical) =
      nativeQueries[i.val].fields.map (value nativeScalar nextPhysical) := by
  obtain ⟨binding, scope⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked i (List.mem_finRange i))
  rw [← fields_value binding old.2, ← fields_value binding next.2]
  apply List.map_congr_left
  intro e member
  apply FieldScope.expression_transport e _ _ 126 (List.all_eq_true.mp scope e member)
  intro index bound
  simp only [Verification.environment, assignment, bound, ite_true]

private theorem enables (i : Fin 29) :
    nativeQueries[i.val].enable = if i = 20 then some (.BaseLayerMemory 21) else none := by
  fin_cases i <;> kernel_rfl

private theorem enable_same {physical nextPhysical : GKRAddress → F} {base extra : Nat → F}
    (old : NativeArithmetic physical base) (next : NativeArithmetic nextPhysical (assignment base extra))
    (i : Fin 29) :
    (nativeQueries[i.val].enable.map physical).getD 1 = (nativeQueries[i.val].enable.map nextPhysical).getD 1 := by
  rw [enables]
  split
  · change physical (.BaseLayerMemory 21) = nextPhysical (.BaseLayerMemory 21)
    have first := old.2 (4,.BaseLayerMemory 21) (by decide +kernel)
    have second := next.2 (4,.BaseLayerMemory 21) (by decide +kernel)
    exact first.symm.trans second
  · rfl

private theorem assert_mem {α : Type} {e : Expression α} {ops : List (FlatOperation α)}
    (h : FlatOperation.assert e ∈ ops) : e ∈ FlatOperation.constraints ops := by
  induction ops using FlatOperation.induct with
  | empty => cases h
  | assert x rest ih =>
    rcases List.mem_cons.mp h with same | mem
    · cases same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih mem)
  | lookup x rest ih =>
    rcases List.mem_cons.mp h with impossible | mem
    · cases impossible
    · exact ih mem

/-- Populating inline data preserves every native arithmetic gate and every actual lookup operand. -/
theorem native {setup : Table F (fields 10)} {decode} {rows : PublicLookupRows setup decode}
    {physical : GKRAddress → F} {base : Nat → F} (extra : Nat → F)
    (old : NativeArithmetic physical base) (matched : NativeLookupsMatched rows.generic physical) :
    ∃ nextPhysical, NativeArithmetic nextPhysical (assignment base extra) ∧
      NativeLookupsMatched rows.generic nextPhysical := by
  have equations : EquationsHold (assignment base extra) := by
    intro setup e member
    have belongs : e ∈ FlatOperation.constraints (importedConstraints setup) := by
      exact assert_mem member
    have scope := List.all_eq_true.mp (equation_scope setup) e belongs
    have equal := FieldScope.expression_transport e (Verification.environment base)
      (Verification.environment (assignment base extra)) 126 scope (fun i hi => by simp [Verification.environment,assignment,hi])
    exact equal.symm.trans (equations_of_native old setup e member)
  obtain ⟨nextPhysical,next⟩ := Completeness.equations_realized equations
  refine ⟨nextPhysical,next,?_⟩
  intro q member enabled
  obtain ⟨i,bound,entry⟩ := List.mem_iff_getElem.mp member
  let index : Fin 29 := ⟨i,bound⟩
  have key : nativeQueries[index.val] = q := entry
  rw [←key] at enabled ⊢
  have sameMask := enable_same old next index
  have sameFields := fields_same old next index
  rw [← sameMask] at enabled
  have valid := matched (nativeQueries[index.val]) (List.getElem_mem _) enabled
  simpa only [sameFields] using valid

theorem row_start (base : Row proth120Modulus Kind) (extra : Nat → F) :
    (row base extra).start = base.start := rfl

theorem row_finish (base : Row proth120Modulus Kind) (extra : Nat → F) :
    (row base extra).finish = base.finish := rfl

theorem row_clock (base : Row proth120Modulus Kind) (extra : Nat → F) :
    (row base extra).clock = base.clock := rfl

theorem row_reads (base : Row proth120Modulus Kind) (extra : Nat → F) :
    (row base extra).reads = base.reads := rfl

theorem row_writes (base : Row proth120Modulus Kind) (extra : Nat → F) :
    (row base extra).writes = base.writes := rfl

theorem row_isRead (base : Row proth120Modulus Kind) (extra : Nat → F) :
    isRead (row base extra) = isRead base := rfl

theorem row_execute (base : Row proth120Modulus Kind) (extra : Nat → F) :
    (row base extra).assignment (row base extra).columns.execute = base.assignment base.columns.execute := rfl

theorem evidence {trace initial base} (extra : Nat → F) (old : NativeRowEvidence trace initial base) :
    NativeRowEvidence trace initial (row base extra) := by
  obtain ⟨rows,physical,arithmetic,matched⟩ := old
  obtain ⟨nextPhysical,next,nextMatched⟩ := native extra arithmetic matched
  exact ⟨rows,nextPhysical,next,nextMatched⟩

end Airbender.UnifiedReduced.Proth120.Inline
