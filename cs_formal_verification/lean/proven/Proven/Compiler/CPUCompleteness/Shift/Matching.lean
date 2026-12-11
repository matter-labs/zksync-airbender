module
public import Proven.Compiler.CPUCompleteness.Shift.LookupViews
public import Proven.Compiler.CPUCompleteness.Common.PublicTables
public import Proven.Compiler.CPUWitnesses.ShiftBinop

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Shift
open NativeArithmetic Trace WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem tuple_membership (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (setup : Table F (fields 10)) (logical : Nat → F)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (fixed : ∀ slot, ∃ index, fixedFields mode logical slot =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index)
    (decoder : ∃ index, CPUWitnesses.ShiftBinop.sourceFields8 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index) :
    ∀ group values, values ∈ CPUWitnesses.ShiftBinop.tuples (project mode logical) group →
      ∃ index, values = NativePublicSetup.rows initial program (.pooled .shiftBinop) group index := by
  have member0 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields0 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 1 index := by
    rw [range_view0]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨0,by decide⟩)
  have member9 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields9 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 1 index := by
    rw [range_view9]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨1,by decide⟩)
  have member1 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields1 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view1]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨0,by decide⟩)
  have member2 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields2 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view2]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨1,by decide⟩)
  have member3 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields3 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view3]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨2,by decide⟩)
  have member4 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields4 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view4]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨3,by decide⟩)
  have member5 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields5 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view5]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨4,by decide⟩)
  have member6 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields6 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view6]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨5,by decide⟩)
  have member7 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields7 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view7]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨6,by decide⟩)
  have member10 : ∃ index, CPUWitnesses.ShiftBinop.sourceFields10 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 2 index := by
    rw [time_view10]
    exact Common.scalar_member initial program (.pooled .shiftBinop) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨7,by decide⟩)
  intro group
  fin_cases group
  · exact (all_cons decoder (all_cons (fixed 0) (all_cons (fixed 1) (all_cons (fixed 2) (all_cons (fixed 3) (all_cons (fixed 4) (by intro value member; cases member)))))))
  · exact (all_cons member0 (all_cons member9 (by intro value member; cases member)))
  · exact (all_cons member1 (all_cons member2 (all_cons member3 (all_cons member4 (all_cons member5 (all_cons member6 (all_cons member7 (all_cons member10 (by intro value member; cases member)))))))))


/-- Source range and timestamp facts, plus the actual program row, construct
    every actual native request with exact natural multiplicities. -/
noncomputable def arguments (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (setup : Table F (fields 10)) (logical : Nat → F) (physical : GKRAddress → F)
    (placement : PlacementAgreement Captures.ShiftBinop.imported.circuit physical (project mode logical))
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (fixed : ∀ slot, ∃ index, fixedFields mode logical slot =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index)
    (decoder : ∃ index, CPUWitnesses.ShiftBinop.sourceFields8 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .shiftBinop) 0 index) :
    NativeLookups.Arguments (NativeLookups.circuitFor (.pooled .shiftBinop))
      (NativeLookups.selectorsFor (.pooled .shiftBinop)) physical (NativePublicSetup.rows initial program (.pooled .shiftBinop)) where
  tuples := CPUWitnesses.ShiftBinop.tuples (project mode logical)
  binding group := (CPUWitnesses.requests_of_enabled physical group (CPUWitnesses.ShiftBinop.operands group)
      (CPUWitnesses.ShiftBinop.resolved group) (CPUWitnesses.ShiftBinop.enabled physical _ placement (by cases mode <;> rfl) group)).trans
    (congrArg Except.ok (CPUWitnesses.ShiftBinop.fields physical _ placement group))
  matching group := LookupArgument.of_membership _ _ (tuple_membership initial program mode setup logical core clocks fixed decoder group)

end Airbender.Compiler.CPUCompleteness.Shift
