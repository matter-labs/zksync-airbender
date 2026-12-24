module
public import Human.Compiler.LegacyPublicSetup
public import Proven.Compiler.LegacyCompleteness.Selectors
public import Proven.Compiler.WorkerConstraints.Values
public import Proven.Compiler.Lookups.NativeRanges
public import Proven.Compiler.Lookups.Clean
public import Proven.KernelRfl
public import Proven.Compiler.LegacyCompleteness.Clock

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness.Setup
open NativeArithmetic WorkerConstraints
set_option warningAsError true

def width : Nat := 8
def limit : Nat := 1249281
noncomputable def setupRow (i : Fin limit) : Vector F width :=
  (Keccak.setupRow Keccak.Controller.rows i).map (fun n : Nat => (n : F))
noncomputable def setupTable : Table F (fields width) := Keccak.setupTable Keccak.Controller.rows

/-- Source table membership is equality with one interpreted row. -/
theorem setup_contains (provided : Array (Vector F (width)))
    (values : Vector F (width)) :
    (setupTable).Contains provided values ↔ ∃ index, values = setupRow index := by
  rfl

/-- Every source setup row fits in the compiled worker trace. -/
theorem setup_fits : limit ≤ Captures.Keccak.imported.circuit.trace_len := by
  decide +kernel

/-- Native generic rows retain every source row, followed only by zero padding. -/
theorem native_row (index : Fin Captures.Keccak.imported.circuit.trace_len) :
    LegacyCompleteness.rows 0 index =
      if bound : index.val < limit then (setupRow ⟨index.val, bound⟩).toList
      else List.replicate (width) 0 := by
  unfold limit width setupRow
  simp only [LegacyCompleteness.rows,Fin.val_zero,↓reduceIte]
  split_ifs
  · exact Vector.toList_map.symm
  · rfl


theorem generic_refinement (provided : Array (Vector F width)) (values : Vector F width) :
    (∃ index : Fin Captures.Keccak.imported.circuit.trace_len, values.toList = LegacyCompleteness.rows 0 index) ↔
      setupTable.Contains provided values := by
  rw [setup_contains]
  constructor
  · rintro ⟨index,same⟩
    rw [native_row] at same
    split at same
    · exact ⟨_,Vector.toList_inj.mp same⟩
    · refine ⟨⟨0,by decide⟩,?_⟩
      apply Vector.toList_inj.mp
      exact same.trans (show List.replicate width 0 = (setupRow ⟨0,by decide⟩).toList from by kernel_rfl)
  · rintro ⟨index,same⟩
    refine ⟨⟨index.val,index.isLt.trans_le setup_fits⟩,?_⟩
    rw [native_row,dite_eq_left index.isLt]
    exact congrArg Vector.toList same

theorem generic_lookup_refinement (expressions : Vector (Airbender.Expression F) width) (logical : Nat → F) :
    (Lookup.mk setupTable.toRaw expressions).Contains (Verification.environment logical) ↔
      ∃ index : Fin Captures.Keccak.imported.circuit.trace_len,
        (expressions.map (Verification.environment logical)).toList = LegacyCompleteness.rows 0 index := by
  change setupTable.Contains ((Verification.environment logical).data.getTable setupTable)
    (expressions.map (Verification.environment logical)) ↔ _
  exact (generic_refinement _ _).symm

/-- Native scalar range membership gives the canonical source bound. -/
theorem scalar_bound (group : Fin 3) (value : F)
    (member : ∃ index : Fin Captures.Keccak.imported.circuit.trace_len,
      [value] = LegacyCompleteness.rows group index)
    (range : group = 1 ∨ group = 2) :
    value.val < (if group = 1 then 65536 else 524288) := by
  obtain ⟨index, same⟩ := member
  rcases range with rfl | rfl
  · exact NativePublicSetup.Proofs.scalar_bound 65536 (by decide) index.val value same
  · exact NativePublicSetup.Proofs.scalar_bound 524288 (by decide) index.val value same

/-- Each compiled worker trace contains both complete scalar prefixes. -/
theorem scalar_fits : 524288 ≤ Captures.Keccak.imported.circuit.trace_len := by
  decide +kernel

/-- A canonical scalar value has its public native row. -/
theorem scalar_membership (group : Fin 3) (value : F)
    (range : group = 1 ∨ group = 2)
    (bounded : value.val < (if group = 1 then 65536 else 524288)) :
    ∃ index : Fin Captures.Keccak.imported.circuit.trace_len,
      [value] = LegacyCompleteness.rows group index := by
  rcases range with rfl | rfl
  · change value.val < 65536 at bounded
    refine ⟨⟨value.val, lt_of_lt_of_le (by omega : value.val < 524288) (scalar_fits)⟩, ?_⟩
    change [value] = [if value.val < 65536 then (value.val : F) else 0]
    rw [ite_eq_left bounded, ZMod.natCast_zmod_val]
  · change value.val < 524288 at bounded
    refine ⟨⟨value.val, bounded.trans_le (scalar_fits)⟩, ?_⟩
    change [value] = [if value.val < 524288 then (value.val : F) else 0]
    rw [ite_eq_left bounded, ZMod.natCast_zmod_val]

/-- A scalar raw lookup retains the reviewed table membership. -/
theorem scalar_contains (table : Table F field) (expression : Airbender.Expression F) (environment : Environment F) :
    (Lookup.mk table.toRaw #v[expression]).Contains environment ↔
      table.Contains (environment.data.getTable table) (expression.eval environment) := by
  simp only [Lookup.Contains, Table.toRaw, ProverData.getTable,
    Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil]
  rfl

/-- The native 16-bit table and the reviewed scalar lookup have the same members. -/
theorem range16_refinement (expression : Airbender.Expression F) (logical : Nat → F) :
    (Verification.range16 expression).Contains (Verification.environment logical) ↔
      ∃ index : Fin Captures.Keccak.imported.circuit.trace_len,
        [expression.eval (Verification.environment logical)] = LegacyCompleteness.rows 1 index := by
  rw [show Verification.range16 expression = Lookup.mk Verification.range16Table.toRaw #v[expression] from rfl, scalar_contains]
  change (∃ index : Fin 65536, expression.eval (Verification.environment logical) = (index.val : F)) ↔ _
  constructor
  · rintro ⟨index, same⟩
    apply scalar_membership 1 _ (Or.inl rfl)
    rw [same, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) index.isLt
  · intro member
    have bounded := scalar_bound 1 _ member (Or.inl rfl)
    exact ⟨⟨_, bounded⟩, (ZMod.natCast_zmod_val _).symm⟩

/-- The native timestamp table and the reviewed scalar lookup have the same members. -/
theorem timestamp_refinement (expression : Airbender.Expression F) (logical : Nat → F) :
    (Trace.timestampLookup expression).Contains (Verification.environment logical) ↔
      ∃ index : Fin Captures.Keccak.imported.circuit.trace_len,
        [expression.eval (Verification.environment logical)] = LegacyCompleteness.rows 2 index := by
  rw [show Trace.timestampLookup expression = Lookup.mk Trace.timestampTable.toRaw #v[expression] from rfl, scalar_contains]
  change (∃ index : Fin 524288, expression.eval (Verification.environment logical) = (index.val : F)) ↔ _
  constructor
  · rintro ⟨index, same⟩
    apply scalar_membership 2 _ (Or.inr rfl)
    rw [same, ZMod.val_natCast]
    exact lt_of_le_of_lt (Nat.mod_le _ _) index.isLt
  · intro member
    have bounded := scalar_bound 2 _ member (Or.inr rfl)
    exact ⟨⟨_, bounded⟩, (ZMod.natCast_zmod_val _).symm⟩

/-- Each tuple emitted by the actual native selectors matches a public worker row. -/
theorem native_member {physical : GKRAddress → F}
    {tuples : Fin 3 → List (List F)}
    (arguments : NativeLookups.Arguments Captures.Keccak.imported.circuit
      LegacyCompleteness.Lookups.selectors physical LegacyCompleteness.rows)
    (binding : ∀ group, NativeLookups.requests Captures.Keccak.imported.circuit
      LegacyCompleteness.Lookups.selectors physical group = .ok (tuples group))
    {group : Fin 3} {values : List F} (member : values ∈ tuples group) :
    ∃ index, values = LegacyCompleteness.rows group index := by
  have same : arguments.tuples group = tuples group :=
    Except.ok.inj ((arguments.binding group).symm.trans (binding group))
  apply (arguments.matching group).member
  rw [same]
  exact member

/-- Per-tuple membership supplies exact native matching with natural multiplicities. -/
noncomputable def native_arguments {physical : GKRAddress → F}
    (tuples : Fin 3 → List (List F))
    (binding : ∀ group, NativeLookups.requests Captures.Keccak.imported.circuit
      LegacyCompleteness.Lookups.selectors physical group = .ok (tuples group))
    (membership : ∀ group values, values ∈ tuples group →
      ∃ index, values = LegacyCompleteness.rows group index) :
    NativeLookups.Arguments Captures.Keccak.imported.circuit
      LegacyCompleteness.Lookups.selectors physical LegacyCompleteness.rows where
  tuples := tuples
  binding := binding
  matching group := LookupArgument.of_membership (LegacyCompleteness.rows group)
    (tuples group) (membership group)

end Airbender.Compiler.LegacyCompleteness.Setup
