module
public import Proven.Compiler.CPUCompleteness.Jump.Views
public import Proven.Compiler.CPUCompleteness.Common.PublicTables
public import Proven.Compiler.CPUWitnesses.JumpBranch

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic Trace WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem tuple_membership (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (setup : Table F (fields 10)) (logical : Nat → F)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (fixed11 : ∃ index, CPUWitnesses.JumpBranch.sourceFields11 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (fixed12 : ∃ index, CPUWitnesses.JumpBranch.sourceFields12 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (fixed13 : ∃ index, CPUWitnesses.JumpBranch.sourceFields13 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (fixed14 : ∃ index, CPUWitnesses.JumpBranch.sourceFields14 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (decoder : ∃ index, CPUWitnesses.JumpBranch.sourceFields10 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index) :
    ∀ group values, values ∈ CPUWitnesses.JumpBranch.tuples (project mode logical) group →
      ∃ index, values = NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) group index := by
  have member0 : ∃ index, CPUWitnesses.JumpBranch.sourceFields0 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 1 index := by
    rw [range_view0]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨0,by decide⟩)
  have member1 : ∃ index, CPUWitnesses.JumpBranch.sourceFields1 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 1 index := by
    rw [range_view1]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨1,by decide⟩)
  have member2 : ∃ index, CPUWitnesses.JumpBranch.sourceFields2 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 1 index := by
    rw [range_view2]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨2,by decide⟩)
  have timeMember3 : ∃ index, CPUWitnesses.JumpBranch.sourceFields3 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view3]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨0,by decide⟩)
  have timeMember4 : ∃ index, CPUWitnesses.JumpBranch.sourceFields4 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view4]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨1,by decide⟩)
  have timeMember5 : ∃ index, CPUWitnesses.JumpBranch.sourceFields5 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view5]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨2,by decide⟩)
  have timeMember6 : ∃ index, CPUWitnesses.JumpBranch.sourceFields6 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view6]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨3,by decide⟩)
  have timeMember7 : ∃ index, CPUWitnesses.JumpBranch.sourceFields7 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view7]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨4,by decide⟩)
  have timeMember8 : ∃ index, CPUWitnesses.JumpBranch.sourceFields8 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view8]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨5,by decide⟩)
  have timeMember9 : ∃ index, CPUWitnesses.JumpBranch.sourceFields9 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view9]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨6,by decide⟩)
  have timeMember16 : ∃ index, CPUWitnesses.JumpBranch.sourceFields16 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 2 index := by
    rw [time_view16]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨7,by decide⟩)
  have member15 : ∃ index, CPUWitnesses.JumpBranch.sourceFields15 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 1 index := by
    rw [range_view15]
    exact Common.scalar_member initial program (.pooled .jumpBranchSlt) 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨3,by decide⟩)
  intro group
  fin_cases group
  · exact (all_cons decoder (all_cons fixed11 (all_cons fixed12 (all_cons fixed13 (all_cons fixed14 (by intro value member; cases member))))))
  · exact (all_cons member0 (all_cons member1 (all_cons member2 (all_cons member15 (by intro value member; cases member)))))
  · exact (all_cons timeMember3 (all_cons timeMember4 (all_cons timeMember5 (all_cons timeMember6 (all_cons timeMember7 (all_cons timeMember8 (all_cons timeMember9 (all_cons timeMember16 (by intro value member; cases member)))))))))


/-- Source range and timestamp facts, plus the actual program row, construct
    every actual native request with exact natural multiplicities. -/
noncomputable def arguments (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (setup : Table F (fields 10)) (logical : Nat → F) (physical : GKRAddress → F)
    (placement : PlacementAgreement Captures.JumpBranch.imported.circuit physical (project mode logical))
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (fixed11 : ∃ index, CPUWitnesses.JumpBranch.sourceFields11 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (fixed12 : ∃ index, CPUWitnesses.JumpBranch.sourceFields12 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (fixed13 : ∃ index, CPUWitnesses.JumpBranch.sourceFields13 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (fixed14 : ∃ index, CPUWitnesses.JumpBranch.sourceFields14 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index)
    (decoder : ∃ index, CPUWitnesses.JumpBranch.sourceFields10 (project mode logical) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index) :
    NativeLookups.Arguments (NativeLookups.circuitFor (.pooled .jumpBranchSlt))
      (NativeLookups.selectorsFor (.pooled .jumpBranchSlt)) physical (NativePublicSetup.rows initial program (.pooled .jumpBranchSlt)) where
  tuples := CPUWitnesses.JumpBranch.tuples (project mode logical)
  binding group := (CPUWitnesses.requests_of_enabled physical group (CPUWitnesses.JumpBranch.operands group)
      (CPUWitnesses.JumpBranch.resolved group) (CPUWitnesses.JumpBranch.enabled physical _ placement rfl group)).trans
    (congrArg Except.ok (CPUWitnesses.JumpBranch.fields physical _ placement group))
  matching group := LookupArgument.of_membership _ _ (tuple_membership initial program mode setup logical core clocks fixed11 fixed12 fixed13 fixed14 decoder group)

end Airbender.Compiler.CPUCompleteness.Jump
