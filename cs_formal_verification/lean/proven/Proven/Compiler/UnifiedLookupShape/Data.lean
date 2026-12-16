module
public import Proven.Compiler.CPUWitnesses.Unified
public import Proven.UnifiedReduced.OpIndex
public import Proven.UnifiedReduced.ArtifactChecks

@[expose] public section
namespace Airbender.Compiler.CPUWitnesses.Unified.Completeness
open NativeArithmetic WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem babyBear_inverse : CircuitField.montgomeryInverse babyBearModulus = 943718400 := rfl

/-- The 26 structured queries in their retained source order. -/
noncomputable def sourceTuple (logical : Nat → F) (i : Fin 26) : List F :=
  (#v[sourceFields0 logical, sourceFields1 logical, sourceFields2 logical, sourceFields3 logical, sourceFields4 logical, sourceFields5 logical, sourceFields6 logical, sourceFields7 logical, sourceFields8 logical, sourceFields9 logical, sourceFields20 logical, sourceFields10 logical, sourceFields19 logical, sourceFields22 logical, sourceFields23 logical, sourceFields24 logical, sourceFields25 logical, sourceFields26 logical, sourceFields11 logical, sourceFields12 logical, sourceFields13 logical, sourceFields14 logical, sourceFields15 logical, sourceFields16 logical, sourceFields17 logical, sourceFields21 logical])[i]

noncomputable def sourceLookup (setup : Table F (Airbender.fields 10)) (i : Fin 26) : Lookup F :=
  if h : i.val < 18 then
    (FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get ⟨i.val,by rw [UnifiedReduced.lookup_count]; exact h⟩
  else (FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))).get
    ⟨i.val - 18, by rw [UnifiedReduced.timestamp_count]; have := i.isLt; omega⟩

noncomputable def sourceEntry (setup : Table F (Airbender.fields 10)) (i : Fin 26) : Array (Airbender.Expression F) :=
  if h : i.val < 18 then
    ((FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
      ⟨i.val,by rw [UnifiedReduced.lookup_count]; exact h⟩).entry.toArray
  else ((FlatOperation.lookups (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))).get
    ⟨i.val - 18,by rw [UnifiedReduced.timestamp_count]; have := i.isLt; omega⟩).entry.toArray

theorem sourceEntry_eq (setup : Table F (Airbender.fields 10)) (i : Fin 26) :
    sourceEntry setup i = (sourceLookup setup i).entry.toArray := by
  unfold sourceEntry sourceLookup
  split_ifs with core
  · have selected : sourceLookup setup i = (FlatOperation.lookups (UnifiedReduced.importedConstraints setup)).get
        ⟨i.val,by rw [UnifiedReduced.lookup_count]; exact core⟩ := by
      unfold sourceLookup
      exact dite_eq_left core
    exact (congrArg (fun query : Lookup F => query.entry.toArray) selected).symm
  · have selected : sourceLookup setup i = (FlatOperation.lookups
        (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus))).get
        ⟨i.val - 18,by rw [UnifiedReduced.timestamp_count]; have := i.isLt; omega⟩ := by
      unfold sourceLookup
      exact dite_eq_right core
    exact (congrArg (fun query : Lookup F => query.entry.toArray) selected).symm

def tableGroup (i : Fin 26) : Fin 3 := if i.val < 13 then 1 else if i.val < 18 then 0 else 2

def tableFor (setup : Table F (Airbender.fields 10)) (group : Fin 3) : RawTable F :=
  if group.val = 0 then setup.toRaw else if group.val = 1 then Verification.range16Table.toRaw else Trace.timestampTable.toRaw

theorem source_table (setup : Table F (Airbender.fields 10)) (i : Fin 26) :
    (sourceLookup setup i).table = tableFor setup (tableGroup i) := by
  fin_cases i <;> rfl


end Airbender.Compiler.CPUWitnesses.Unified.Completeness
