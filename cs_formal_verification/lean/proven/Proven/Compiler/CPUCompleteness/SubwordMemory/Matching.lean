module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Data
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Time
public import Proven.Compiler.CPUWitnesses.SubwordMemory

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace WorkerConstraints UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem tuple_membership (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (conditions : Conditions mode args)
    (pcFits : s.pc+4 < 4294967296) (aligned : s.time%4 = 0)
    (earlier : ∀ port, s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288)
    (decoder : ∃ index, CPUWitnesses.SubwordMemory.sourceFields10 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index) :
    ∀ group values, values ∈ CPUWitnesses.SubwordMemory.tuples (assignment mode s args (result mode (ROM.wordsRV initial) args)) group →
      ∃ index, values = NativePublicSetup.rows initial program (.pooled .subwordMemory) group index := by
  have clear := clear_member initial program mode s args (result mode (ROM.wordsRV initial) args)
  have data := data_member initial program mode s args conditions
  have member0 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields0 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 1 index := by
    rw [range_view0]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 1 _ (Or.inl rfl) (range_bounds mode s args _ pcFits ⟨0,by decide⟩)
  have member1 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields1 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 1 index := by
    rw [range_view1]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 1 _ (Or.inl rfl) (range_bounds mode s args _ pcFits ⟨1,by decide⟩)
  have member2 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields2 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 1 index := by
    rw [range_view2]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 1 _ (Or.inl rfl) (range_bounds mode s args _ pcFits ⟨2,by decide⟩)
  have member11 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields11 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 1 index := by
    rw [range_view11]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 1 _ (Or.inl rfl) (range_bounds mode s args _ pcFits ⟨3,by decide⟩)
  have member12 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields12 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 1 index := by
    rw [range_view12]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 1 _ (Or.inl rfl) (range_bounds mode s args _ pcFits ⟨4,by decide⟩)
  have member3 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields3 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view3]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨0,by decide⟩)
  have member4 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields4 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view4]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨1,by decide⟩)
  have member5 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields5 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view5]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨2,by decide⟩)
  have member6 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields6 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view6]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨3,by decide⟩)
  have member7 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields7 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view7]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨4,by decide⟩)
  have member8 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields8 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view8]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨5,by decide⟩)
  have member9 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields9 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view9]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨6,by decide⟩)
  have member13 : ∃ index, CPUWitnesses.SubwordMemory.sourceFields13 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 2 index := by
    rw [time_view13]
    exact Common.scalar_member initial program (.pooled .subwordMemory) 2 _ (Or.inr rfl) (time_bounds mode s args _ aligned earlier fits ⟨7,by decide⟩)
  intro group
  fin_cases group
  · exact (all_cons decoder (all_cons clear (all_cons data (by intro value member; cases member))))
  · exact (all_cons member0 (all_cons member1 (all_cons member2 (all_cons member11 (all_cons member12 (by intro value member; cases member))))))
  · exact (all_cons member3 (all_cons member4 (all_cons member5 (all_cons member6 (all_cons member7 (all_cons member8 (all_cons member9 (all_cons member13 (by intro value member; cases member)))))))))

noncomputable def arguments (initial : RV.State) (program : List RVMachineProgramEntry)
    (mode : Mode) (s : Modular.FrameConstruction.Parameters) (args : Arguments) (conditions : Conditions mode args)
    (pcFits : s.pc+4 < 4294967296) (aligned : s.time%4 = 0)
    (earlier : ∀ port, s.previous port < s.time+port.val) (fits : s.time+4 < 524288*524288)
    (physical : GKRAddress → F)
    (placement : PlacementAgreement Captures.SubwordMemory.imported.circuit physical (assignment mode s args (result mode (ROM.wordsRV initial) args)))
    (decoder : ∃ index, CPUWitnesses.SubwordMemory.sourceFields10 (assignment mode s args (result mode (ROM.wordsRV initial) args)) =
      NativePublicSetup.rows initial program (.pooled .subwordMemory) 0 index) :
    NativeLookups.Arguments (NativeLookups.circuitFor (.pooled .subwordMemory))
      (NativeLookups.selectorsFor (.pooled .subwordMemory)) physical (NativePublicSetup.rows initial program (.pooled .subwordMemory)) where
  tuples := CPUWitnesses.SubwordMemory.tuples (assignment mode s args (result mode (ROM.wordsRV initial) args))
  binding group := (CPUWitnesses.requests_of_enabled physical group (CPUWitnesses.SubwordMemory.operands group)
      (CPUWitnesses.SubwordMemory.resolved group) (CPUWitnesses.SubwordMemory.enabled physical _ placement rfl group)).trans
    (congrArg Except.ok (CPUWitnesses.SubwordMemory.fields physical _ placement group))
  matching group := LookupArgument.of_membership _ _
    (tuple_membership initial program mode s args conditions pcFits aligned earlier fits decoder group)

end Airbender.Compiler.CPUCompleteness.SubwordMemory
