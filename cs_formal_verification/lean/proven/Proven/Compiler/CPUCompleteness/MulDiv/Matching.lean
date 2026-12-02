module
public import Proven.Compiler.CPUCompleteness.MulDiv.Fixed
public import Proven.Compiler.CPUCompleteness.MulDiv.Time
public import Proven.Compiler.CPUWitnesses.MulDiv

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.MulDiv
open NativeArithmetic Trace WorkerConstraints UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem tuple_membership (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (pcFits : s.pc+4 < 4294967296) (aligned : s.time%4 = 0)
    (earlier : ∀ port, s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288)
    (decoder : ∃ index, CPUWitnesses.MulDiv.sourceFields14 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index) :
    ∀ group values, values ∈ CPUWitnesses.MulDiv.tuples (assignment mode s args) group →
      ∃ index, values = NativePublicSetup.rows initial program (.pooled .mulDiv) group index := by
  have member15 := fixed_member15 initial program mode s args
  have member16 := fixed_member16 initial program mode s args
  have member17 := fixed_member17 initial program mode s args
  have member18 := fixed_member18 initial program mode s args
  have member19 := fixed_member19 initial program mode s args
  have member20 := fixed_member20 initial program mode s args
  have member23 := fixed_member23 initial program mode s args
  have member24 := fixed_member24 initial program mode s args
  have member0 : ∃ index, CPUWitnesses.MulDiv.sourceFields0 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view0]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨0,by decide⟩)
  have member1 : ∃ index, CPUWitnesses.MulDiv.sourceFields1 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view1]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨1,by decide⟩)
  have member2 : ∃ index, CPUWitnesses.MulDiv.sourceFields2 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view2]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨2,by decide⟩)
  have member3 : ∃ index, CPUWitnesses.MulDiv.sourceFields3 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view3]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨3,by decide⟩)
  have member4 : ∃ index, CPUWitnesses.MulDiv.sourceFields4 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view4]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨4,by decide⟩)
  have member5 : ∃ index, CPUWitnesses.MulDiv.sourceFields5 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view5]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨5,by decide⟩)
  have member6 : ∃ index, CPUWitnesses.MulDiv.sourceFields6 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view6]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨6,by decide⟩)
  have member21 : ∃ index, CPUWitnesses.MulDiv.sourceFields21 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 1 index := by
    rw [range_view21]
    exact Common.scalar_member initial program (.pooled .mulDiv) 1 _ (Or.inl rfl) (range_bounds mode s args pcFits ⟨7,by decide⟩)
  have member7 : ∃ index, CPUWitnesses.MulDiv.sourceFields7 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view7]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨0,by decide⟩)
  have member8 : ∃ index, CPUWitnesses.MulDiv.sourceFields8 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view8]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨1,by decide⟩)
  have member9 : ∃ index, CPUWitnesses.MulDiv.sourceFields9 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view9]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨2,by decide⟩)
  have member10 : ∃ index, CPUWitnesses.MulDiv.sourceFields10 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view10]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨3,by decide⟩)
  have member11 : ∃ index, CPUWitnesses.MulDiv.sourceFields11 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view11]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨4,by decide⟩)
  have member12 : ∃ index, CPUWitnesses.MulDiv.sourceFields12 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view12]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨5,by decide⟩)
  have member13 : ∃ index, CPUWitnesses.MulDiv.sourceFields13 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view13]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨6,by decide⟩)
  have member22 : ∃ index, CPUWitnesses.MulDiv.sourceFields22 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 2 index := by
    rw [time_view22]
    exact Common.scalar_member initial program (.pooled .mulDiv) 2 _ (Or.inr rfl) (time_bounds mode s args aligned earlier fits ⟨7,by decide⟩)
  intro group
  fin_cases group
  · exact all_cons decoder (all_cons member15 (all_cons member16 (all_cons member17 (all_cons member18 (all_cons member19 (all_cons member20 (all_cons member23 (all_cons member24 ((by intro value member; cases member))))))))))
  · exact all_cons member0 (all_cons member1 (all_cons member2 (all_cons member3 (all_cons member4 (all_cons member5 (all_cons member6 (all_cons member21 ((by intro value member; cases member)))))))))
  · exact all_cons member7 (all_cons member8 (all_cons member9 (all_cons member10 (all_cons member11 (all_cons member12 (all_cons member13 (all_cons member22 ((by intro value member; cases member)))))))))

noncomputable def arguments (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments)
    (pcFits : s.pc+4 < 4294967296) (aligned : s.time%4 = 0)
    (earlier : ∀ port, s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288)
    (physical : GKRAddress → F)
    (placement : PlacementAgreement Captures.MulDiv.imported.circuit physical (assignment mode s args))
    (decoder : ∃ index, CPUWitnesses.MulDiv.sourceFields14 (assignment mode s args) =
      NativePublicSetup.rows initial program (.pooled .mulDiv) 0 index) :
    NativeLookups.Arguments (NativeLookups.circuitFor (.pooled .mulDiv))
      (NativeLookups.selectorsFor (.pooled .mulDiv)) physical (NativePublicSetup.rows initial program (.pooled .mulDiv)) where
  tuples := CPUWitnesses.MulDiv.tuples (assignment mode s args)
  binding group := (CPUWitnesses.requests_of_enabled physical group (CPUWitnesses.MulDiv.operands group)
      (CPUWitnesses.MulDiv.resolved group) (CPUWitnesses.MulDiv.enabled physical _ placement rfl group)).trans
    (congrArg Except.ok (CPUWitnesses.MulDiv.fields physical _ placement group))
  matching group := LookupArgument.of_membership _ _
    (tuple_membership initial program mode s args pcFits aligned earlier fits decoder group)

end Airbender.Compiler.CPUCompleteness.MulDiv
