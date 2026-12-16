module
public import Proven.Compiler.CPUCompleteness.WordMemory.Views
public import Proven.Compiler.CPUCompleteness.Common.PublicTables
public import Proven.Compiler.CPUWitnesses.WordMemory

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.WordMemory
open NativeArithmetic Trace WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem tuple_membership (initial : RV.State) (program : List RVMachineProgramEntry)
    (setup : Table F (fields 10)) (logical : Nat → F)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (rom : ∃ index, CPUWitnesses.WordMemory.sourceFields12 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index)
    (decoder : ∃ index, CPUWitnesses.WordMemory.sourceFields8 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index) :
    ∀ group values, values ∈ CPUWitnesses.WordMemory.tuples (project logical) group →
      ∃ index, values = NativePublicSetup.rows initial program (.pooled .wordMemory) group index := by
  have member0 : ∃ index, CPUWitnesses.WordMemory.sourceFields0 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 1 index := by
    rw [range_view0]
    exact Common.scalar_member initial program (.pooled .wordMemory) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨0,by decide⟩)
  have member9 : ∃ index, CPUWitnesses.WordMemory.sourceFields9 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 1 index := by
    rw [range_view9]
    exact Common.scalar_member initial program (.pooled .wordMemory) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨1,by decide⟩)
  have member11 : ∃ index, CPUWitnesses.WordMemory.sourceFields11 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 1 index := by
    rw [range_view11]
    exact Common.scalar_member initial program (.pooled .wordMemory) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨2,by decide⟩)
  have member1 : ∃ index, CPUWitnesses.WordMemory.sourceFields1 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view1]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨0,by decide⟩)
  have member2 : ∃ index, CPUWitnesses.WordMemory.sourceFields2 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view2]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨1,by decide⟩)
  have member3 : ∃ index, CPUWitnesses.WordMemory.sourceFields3 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view3]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨2,by decide⟩)
  have member4 : ∃ index, CPUWitnesses.WordMemory.sourceFields4 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view4]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨3,by decide⟩)
  have member5 : ∃ index, CPUWitnesses.WordMemory.sourceFields5 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view5]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨4,by decide⟩)
  have member6 : ∃ index, CPUWitnesses.WordMemory.sourceFields6 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view6]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨5,by decide⟩)
  have member7 : ∃ index, CPUWitnesses.WordMemory.sourceFields7 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view7]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨6,by decide⟩)
  have member10 : ∃ index, CPUWitnesses.WordMemory.sourceFields10 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 2 index := by
    rw [time_view10]
    exact Common.scalar_member initial program (.pooled .wordMemory) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨7,by decide⟩)
  intro group
  fin_cases group
  · exact (all_cons decoder (all_cons rom (by intro value member; cases member)))
  · exact (all_cons member0 (all_cons member9 (all_cons member11 (by intro value member; cases member))))
  · exact (all_cons member1 (all_cons member2 (all_cons member3 (all_cons member4 (all_cons member5 (all_cons member6 (all_cons member7 (all_cons member10 (by intro value member; cases member)))))))))

/-- Source range and timestamp facts, plus the actual program row, construct
    every actual native request with exact natural multiplicities. -/
noncomputable def arguments (initial : RV.State) (program : List RVMachineProgramEntry)
    (setup : Table F (fields 10)) (logical : Nat → F) (physical : GKRAddress → F)
    (placement : PlacementAgreement Captures.WordMemory.imported.circuit physical (project logical))
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (rom : ∃ index, CPUWitnesses.WordMemory.sourceFields12 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index)
    (decoder : ∃ index, CPUWitnesses.WordMemory.sourceFields8 (project logical) =
      NativePublicSetup.rows initial program (.pooled .wordMemory) 0 index) :
    NativeLookups.Arguments (NativeLookups.circuitFor (.pooled .wordMemory))
      (NativeLookups.selectorsFor (.pooled .wordMemory)) physical (NativePublicSetup.rows initial program (.pooled .wordMemory)) where
  tuples := CPUWitnesses.WordMemory.tuples (project logical)
  binding group := (CPUWitnesses.requests_of_enabled physical group (CPUWitnesses.WordMemory.operands group)
      (CPUWitnesses.WordMemory.resolved group) (CPUWitnesses.WordMemory.enabled physical _ placement rfl group)).trans
    (congrArg Except.ok (CPUWitnesses.WordMemory.fields physical _ placement group))
  matching group := LookupArgument.of_membership _ _ (tuple_membership initial program setup logical core clocks rom decoder group)

end Airbender.Compiler.CPUCompleteness.WordMemory
