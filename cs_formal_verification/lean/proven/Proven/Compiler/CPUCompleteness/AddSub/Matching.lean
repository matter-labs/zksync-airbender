module
public import Proven.Compiler.CPUCompleteness.AddSub.Views
public import Proven.Compiler.CPUWitnesses.AddSub

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.AddSub
open NativeArithmetic Trace WorkerConstraints
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

private theorem scalar_capacity : 524288 ≤ Captures.AddSub.imported.circuit.trace_len := by decide +kernel

theorem scalar_member (initial : RV.State) (program : List RVMachineProgramEntry) (group : Fin 3) (value : F)
    (kind : group = 1 ∨ group = 2) (bound : value.val < if group = 1 then 65536 else 524288) :
    ∃ index, [value] = NativePublicSetup.rows initial program (.pooled .addSub) group index := by
  rcases kind with rfl | rfl
  · change value.val < 65536 at bound
    refine ⟨⟨value.val,lt_of_lt_of_le (by omega : value.val < 524288) scalar_capacity⟩,?_⟩
    change [value] = [if value.val < 65536 then (value.val : F) else 0]
    rw [ite_eq_left bound,ZMod.natCast_zmod_val]
  · change value.val < 524288 at bound
    refine ⟨⟨value.val,bound.trans_le scalar_capacity⟩,?_⟩
    change [value] = [if value.val < 524288 then (value.val : F) else 0]
    rw [ite_eq_left bound,ZMod.natCast_zmod_val]

theorem tuple_membership (initial : RV.State) (program : List RVMachineProgramEntry)
    (setup : Table F (fields 10)) (logical : Nat → F)
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (decoder : ∃ index, CPUWitnesses.AddSub.sourceFields12 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 0 index) :
    ∀ group values, values ∈ CPUWitnesses.AddSub.tuples (project logical) group →
      ∃ index, values = NativePublicSetup.rows initial program (.pooled .addSub) group index := by
  have member0 : ∃ index, CPUWitnesses.AddSub.sourceFields0 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 1 index := by
    rw [range_view0]
    exact scalar_member initial program 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨0,by decide⟩)
  have member1 : ∃ index, CPUWitnesses.AddSub.sourceFields1 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 1 index := by
    rw [range_view1]
    exact scalar_member initial program 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨1,by decide⟩)
  have member2 : ∃ index, CPUWitnesses.AddSub.sourceFields2 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 1 index := by
    rw [range_view2]
    exact scalar_member initial program 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨2,by decide⟩)
  have member3 : ∃ index, CPUWitnesses.AddSub.sourceFields3 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 1 index := by
    rw [range_view3]
    exact scalar_member initial program 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨3,by decide⟩)
  have member4 : ∃ index, CPUWitnesses.AddSub.sourceFields4 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 1 index := by
    rw [range_view4]
    exact scalar_member initial program 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨4,by decide⟩)
  have member13 : ∃ index, CPUWitnesses.AddSub.sourceFields13 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 1 index := by
    rw [range_view13]
    exact scalar_member initial program 1 _ (Or.inl rfl) (source_range16 setup logical core ⟨5,by decide⟩)
  have member5 : ∃ index, CPUWitnesses.AddSub.sourceFields5 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view5]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨0,by decide⟩)
  have member6 : ∃ index, CPUWitnesses.AddSub.sourceFields6 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view6]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨1,by decide⟩)
  have member7 : ∃ index, CPUWitnesses.AddSub.sourceFields7 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view7]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨2,by decide⟩)
  have member8 : ∃ index, CPUWitnesses.AddSub.sourceFields8 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view8]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨3,by decide⟩)
  have member9 : ∃ index, CPUWitnesses.AddSub.sourceFields9 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view9]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨4,by decide⟩)
  have member10 : ∃ index, CPUWitnesses.AddSub.sourceFields10 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view10]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨5,by decide⟩)
  have member11 : ∃ index, CPUWitnesses.AddSub.sourceFields11 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view11]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨6,by decide⟩)
  have member14 : ∃ index, CPUWitnesses.AddSub.sourceFields14 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 2 index := by
    rw [time_view14]
    exact scalar_member initial program 2 _ (Or.inr rfl) (source_timestamp logical clocks ⟨7,by decide⟩)
  intro group
  fin_cases group
  · exact all_cons decoder (by intro value member; cases member)
  · exact (all_cons member0 (all_cons member1 (all_cons member2 (all_cons member3 (all_cons member4 (all_cons member13 (by intro value member; cases member)))))))
  · exact (all_cons member5 (all_cons member6 (all_cons member7 (all_cons member8 (all_cons member9 (all_cons member10 (all_cons member11 (all_cons member14 (by intro value member; cases member)))))))))

/-- Source range and timestamp facts, plus the actual program row, construct
    every actual native request with exact natural multiplicities. -/
noncomputable def arguments (initial : RV.State) (program : List RVMachineProgramEntry)
    (setup : Table F (fields 10)) (logical : Nat → F) (physical : GKRAddress → F)
    (placement : PlacementAgreement Captures.AddSub.imported.circuit physical (project logical))
    (core : FlatOperation.ConstraintsHoldFlat (Verification.environment logical) (UnifiedReduced.importedConstraints setup))
    (clocks : FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
      (UnifiedReduced.importedConstraintsTimestampLookups (p := babyBearModulus)))
    (decoder : ∃ index, CPUWitnesses.AddSub.sourceFields12 (project logical) =
      NativePublicSetup.rows initial program (.pooled .addSub) 0 index) :
    NativeLookups.Arguments (NativeLookups.circuitFor (.pooled .addSub))
      (NativeLookups.selectorsFor (.pooled .addSub)) physical (NativePublicSetup.rows initial program (.pooled .addSub)) where
  tuples := CPUWitnesses.AddSub.tuples (project logical)
  binding group := (CPUWitnesses.requests_of_enabled physical group (CPUWitnesses.AddSub.operands group)
      (CPUWitnesses.AddSub.resolved group) (CPUWitnesses.AddSub.enabled physical _ placement rfl group)).trans
    (congrArg Except.ok (CPUWitnesses.AddSub.fields physical _ placement group))
  matching group := LookupArgument.of_membership _ _ (tuple_membership initial program setup logical core clocks decoder group)

end Airbender.Compiler.CPUCompleteness.AddSub
