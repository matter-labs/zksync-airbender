module
public import Proven.Compiler.UnifiedLookupShape
public import Proven.Compiler.UnifiedSetupCompleteness
public import Proven.Constraints

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

private theorem singleton (v : Vector F 1) : v = #v[v[0]] := by
  apply Vector.ext
  intro i bound
  have zero : i = 0 := by omega
  subst i
  rfl

/-- Construct actual native public-table membership from the corresponding
    source-table witness, including the inverse fixed/ROM region permutation. -/
theorem raw_member (initial : RV.State) (program : List Trace.RVMachineProgramEntry)
    (group : Fin 3) (xs : List F)
    (member : ∃ v : Vector F (tableFor (UnifiedReduced.Setup.tableRV initial) group).arity,
      xs = v.toList ∧ (tableFor (UnifiedReduced.Setup.tableRV initial) group).Contains #[] v) :
    ∃ index, xs = NativePublicSetup.rows initial program .unified group index := by
  fin_cases group
  · change ∃ v : Vector F 10, xs = v.toList ∧ (UnifiedReduced.Setup.tableRV initial).toRaw.Contains #[] v at member
    obtain ⟨v,same,valid⟩ := member
    simp only [Table.toRaw, Array.map_empty] at valid
    change ∃ row : Fin 2097537, v = (UnifiedReduced.Setup.rowWith (Trace.ROM.wordsRV initial) row).map (fun (n : Nat) => (n : F)) at valid
    obtain ⟨row,rfl⟩ := valid
    obtain ⟨index,equal⟩ := NativePublicSetup.Completeness.unified_fixed initial program row
    exact ⟨index,same.trans equal⟩
  · change ∃ v : Vector F 1, xs = v.toList ∧ Verification.range16Table.toRaw.Contains #[] v at member
    obtain ⟨v,same,row,value⟩ := member
    have one := singleton v
    rw [one] at value
    change v[0] = (row.val : F) at value
    have equal : v.toList = [(row.val : F)] := by rw [one,value]; rfl
    obtain ⟨index,native⟩ := NativePublicSetup.Completeness.unified_range16 initial program row
    exact ⟨index,same.trans (equal.trans native)⟩
  · change ∃ v : Vector F 1, xs = v.toList ∧ Trace.timestampTable.toRaw.Contains #[] v at member
    obtain ⟨v,same,row,value⟩ := member
    have one := singleton v
    rw [one] at value
    change v[0] = (row.val : F) at value
    have equal : v.toList = [(row.val : F)] := by rw [one,value]; rfl
    obtain ⟨index,native⟩ := NativePublicSetup.Completeness.unified_timestamp initial program row
    exact ⟨index,same.trans (equal.trans native)⟩

theorem source_contains (initial : RV.State) (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.clockConstraints (UnifiedReduced.Setup.tableRV initial))) (i : Fin 26) :
    (sourceLookup (UnifiedReduced.Setup.tableRV initial) i).Contains (Verification.environment logical) := by
  unfold sourceLookup
  split_ifs with core
  · exact Verification.lookup_of_holds
      (Verification.holds_of_sublist holds (List.sublist_append_left _ _)) _
  · exact Verification.lookup_of_holds
      (Verification.holds_of_sublist holds (List.sublist_append_right _ _)) _

/-- Every non-decoder native tuple is supplied by the constructed source row. -/
theorem source_member (initial : RV.State) (program : List Trace.RVMachineProgramEntry) (logical : Nat → F)
    (holds : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.clockConstraints (UnifiedReduced.Setup.tableRV initial))) (i : Fin 26) :
    ∃ index, sourceTuple logical i = NativePublicSetup.rows initial program .unified (tableGroup i) index := by
  apply raw_member initial program (tableGroup i) (sourceTuple logical i)
  rw [← source_table]
  refine ⟨(sourceLookup (UnifiedReduced.Setup.tableRV initial) i).entry.map
    (fun e => e.eval (Verification.environment logical)), ?_, ?_⟩
  · exact (source_fields _ logical i).trans Vector.toList_map.symm
  · exact source_contains initial logical holds i

end Airbender.Compiler.CPUWitnesses.Unified.Completeness
