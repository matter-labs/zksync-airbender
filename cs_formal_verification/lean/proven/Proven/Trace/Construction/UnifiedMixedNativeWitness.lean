module
public import Proven.Final.Trace.UnifiedReduced.BabyBearCompleteness
public import Proven.Trace.Construction.UnifiedCompletenessWitness
import all Init.Data.Range.Basic

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedMixedWitness
open Arithmetic UnifiedReduced Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- A complete native mixed trace includes an actual RAM-changing bigint call
    and one consumed CSR input, with every challenge an independent variable. -/
theorem native_complete : ∃ native : UnifiedTrace babyBearModulus,
    BabyBear.NativeTraceInputs UnifiedBoundary.Witness.challenges native initial BabyBear.trackedCells ∧
      native.rows.length = 5 ∧ native.terminal.word.toBitVec = 20 ∧
      ExternalStream.count Machine.unifiedIsRead native.rows = 1 ∧
      after.getReg 6 = 7 ∧ RV.read after.mem 0x400000 4 = 1 := by
  obtain ⟨native,_,soundness,_,extended,length,pc,stream,_⟩ := BabyBear.execution_completeness 5 initial 5 after admissible run
  have accepted := UnifiedMixedBoundary.inputs_of_commitment soundness (extended _ UnifiedBoundary.Witness.challenges).2
  have inputCount := congrArg List.length stream
  simp only [List.length_drop] at inputCount
  change 1 = 2-ExternalStream.count Machine.unifiedIsRead native.rows at inputCount
  refine ⟨native,accepted,length,?_,by omega,final_values.1,final_values.2.1⟩
  exact pc.trans (by kernel_rfl)

/-- A public decoder slot can contain special5 without executing it. -/
def special5Initial : RV.State where
  pc := 0
  regFile _ := 0
  rom address := (0x7cb01073 : BitVec 32).extractLsb' (8*address.toNat) 8
  mem _ := 0
  input := []

def special5Entry : RVMachineProgramEntry :=
  ⟨0,0x7cb01073,⟨.unified,0,0x7cb,0,⟨0,0⟩,128,0⟩⟩

theorem special5_program : CanonicalProgram.program special5Initial 1 = [special5Entry] := by
  kernel_rfl

theorem special5_admissible : BabyBear.ExecutionAdmissible 1 special5Initial 0 := by
  refine ⟨⟨rfl,fun reg => by simp [special5Initial,RV.State.getReg],fun _ => rfl⟩,by decide,?_,by decide,by decide,?_⟩
  all_goals intro k bound; omega

/-- Regression: fixed public tables need not exclude unexecuted special5 words.
    The original soundness premises still have their separate committed witness. -/
theorem unexecuted_special5_complete :
    ¬ Machine.NoSpecial5 (CanonicalProgram.program special5Initial 1) ∧
    ∃ native : UnifiedTrace babyBearModulus, ∃ main : BabyBear.NativeTraceCommitment native special5Initial BabyBear.trackedCells,
      main.program = CanonicalProgram.program special5Initial 1 ∧
      ∀ (E : Type) [CommRing E] (challenges : NativeMemory.Challenges E), main.Extends challenges := by
  constructor
  · intro excluded
    have member : special5Entry ∈ CanonicalProgram.program special5Initial 1 := by rw [special5_program]; simp
    exact excluded special5Entry member (by kernel_rfl)
  · obtain ⟨native,main,_,binding,extended,_,_,_,_⟩ :=
      BabyBear.execution_completeness 1 special5Initial 0 special5Initial special5_admissible rfl
    exact ⟨native,main,binding,fun E _ challenges => (extended E challenges).1⟩

end Airbender.Trace.Construction.UnifiedMixedWitness
