module
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Data
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Ranges
public import Proven.Compiler.CPUCompleteness.SubwordMemory.Scalar

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.SubwordMemory
open NativeArithmetic Trace UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem source_clear_view (setup : Table F (fields 9)) (w : Nat → F) :
    ((FlatOperation.lookups (Airbender.SubwordMemory.importedConstraints setup)).get
      ⟨5,by change 5 < 7; decide⟩).entry.toList.map (Airbender.Expression.eval (Verification.environment w)) =
      CPUWitnesses.SubwordMemory.sourceFields14 w := by
  dsimp only [Vector.toList]
  op_index
  norm_num [CPUWitnesses.SubwordMemory.sourceFields14,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,Artifact.signedCoefficient,CircuitField.signedScalar,
    CircuitField.canonical,CircuitField.montgomeryInverse,CircuitField.babyBear,Coefficient.canonical,
    Fp.ofNat,montgomeryInverse,babyBearModulus]

theorem source_data_view (setup : Table F (fields 9)) (w : Nat → F) :
    ((FlatOperation.lookups (Airbender.SubwordMemory.importedConstraints setup)).get
      ⟨6,by change 6 < 7; decide⟩).entry.toList.map (Airbender.Expression.eval (Verification.environment w)) =
      CPUWitnesses.SubwordMemory.sourceFields15 w := by
  dsimp only [Vector.toList]
  op_index
  norm_num [CPUWitnesses.SubwordMemory.sourceFields15,Import.expression,Import.sum,Import.product,Import.constant,
    Airbender.Expression.eval,Verification.environment,Artifact.signedCoefficient,CircuitField.signedScalar,
    CircuitField.canonical,CircuitField.montgomeryInverse,CircuitField.babyBear,Coefficient.canonical,
    Fp.ofNat,montgomeryInverse,babyBearModulus]

/-- The original two source table lookups follow from the same actual tuples
    already used by the native certificate. -/
theorem source_table_member (rom : Nat → BitVec 32) (w : Nat → F) (query : Fin 2)
    (found : ∃ index : Fin 13238273,
      (if query.val = 0 then CPUWitnesses.SubwordMemory.sourceFields14 w else CPUWitnesses.SubwordMemory.sourceFields15 w) =
        (Verification.subwordRow rom index).toList.map (fun n : Nat => (n : F))) :
    ((FlatOperation.lookups (Airbender.SubwordMemory.importedConstraints (Verification.subwordTable rom))).get
      ⟨5+query.val,by have bound := query.isLt; change 5+query.val < 7; omega⟩).Contains (Verification.environment w) := by
  obtain ⟨index,member⟩ := found
  fin_cases query
  all_goals simp only [↓reduceIte] at member
  · have viewed := source_clear_view (Verification.subwordTable rom) w
    have tuple := viewed.trans member
    have equality :
        (((FlatOperation.lookups (Airbender.SubwordMemory.importedConstraints (Verification.subwordTable rom))).get
          ⟨5,by change 5 < 7; decide⟩).entry.map (Airbender.Expression.eval (Verification.environment w))) =
          (Verification.subwordRow rom index).map (fun n : Nat => (n : F)) := by
      apply Vector.toList_inj.mp
      simpa only [Vector.toList_map] using tuple
    change (Verification.subwordTable rom).Contains #[]
      (fromElements ((((FlatOperation.lookups (Airbender.SubwordMemory.importedConstraints (Verification.subwordTable rom))).get
        ⟨5,by change 5 < 7; decide⟩).entry.map (Airbender.Expression.eval (Verification.environment w)))))
    rw [equality]
    exact ⟨index,rfl⟩
  · have viewed := source_data_view (Verification.subwordTable rom) w
    have tuple := viewed.trans member
    have equality :
        (((FlatOperation.lookups (Airbender.SubwordMemory.importedConstraints (Verification.subwordTable rom))).get
          ⟨6,by change 6 < 7; decide⟩).entry.map (Airbender.Expression.eval (Verification.environment w))) =
          (Verification.subwordRow rom index).map (fun n : Nat => (n : F)) := by
      apply Vector.toList_inj.mp
      simpa only [Vector.toList_map] using tuple
    change (Verification.subwordTable rom).Contains #[]
      (fromElements ((((FlatOperation.lookups (Airbender.SubwordMemory.importedConstraints (Verification.subwordTable rom))).get
        ⟨6,by change 6 < 7; decide⟩).entry.map (Airbender.Expression.eval (Verification.environment w)))))
    rw [equality]
    exact ⟨index,rfl⟩

theorem source_data_found (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (conditions : Conditions mode args) :
    ∃ index : Fin 13238273, CPUWitnesses.SubwordMemory.sourceFields15 (assignment mode s args (result mode rom args)) =
      (Verification.subwordRow rom index).toList.map (fun n : Nat => (n : F)) := by
  cases store : mode.store
  · rcases rom_bit args with ram | inside
    · obtain ⟨index,member⟩ := ram_row rom mode args conditions
      exact ⟨index,(ram_query rom mode s args store ram).trans
        (congrArg (fun row : Vector Nat 9 => row.toList.map (fun n : Nat => (n : F))) member)⟩
    · obtain ⟨index,member⟩ := rom_row rom mode args conditions inside
      exact ⟨index,(rom_query rom mode s args conditions store inside).trans
        (congrArg (fun row : Vector Nat 9 => row.toList.map (fun n : Nat => (n : F))) member)⟩
  · obtain ⟨index,member⟩ := store_row rom mode args
    exact ⟨index,(store_query rom mode s args conditions store).trans
      (congrArg (fun row : Vector Nat 9 => row.toList.map (fun n : Nat => (n : F))) member)⟩

theorem source_core (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (conditions : Conditions mode args) (pcFits : s.pc+4 < 4294967296) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment mode s args (result mode rom args)))
      (Airbender.SubwordMemory.importedConstraints (Verification.subwordTable rom)) := by
  apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
  refine ⟨equations_zero _ mode s args _ conditions,?_⟩
  intro lookup member
  obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
  change i < 7 at bound
  interval_cases i
  · op_index
    apply Verification.range16_contains
    simpa [Airbender.Expression.eval,Verification.environment,rangeValues,Arithmetic.limbBase] using
      range_bounds mode s args (result mode rom args) pcFits ⟨3,by decide⟩
  · op_index
    apply Verification.range16_contains
    simpa [Airbender.Expression.eval,Verification.environment,rangeValues,Arithmetic.limbBase] using
      range_bounds mode s args (result mode rom args) pcFits ⟨0,by decide⟩
  · op_index
    apply Verification.range16_contains
    simpa [Airbender.Expression.eval,Verification.environment,rangeValues,Arithmetic.limbBase] using
      range_bounds mode s args (result mode rom args) pcFits ⟨4,by decide⟩
  · op_index
    apply Verification.range16_contains
    simpa [Airbender.Expression.eval,Verification.environment,rangeValues,Arithmetic.limbBase] using
      range_bounds mode s args (result mode rom args) pcFits ⟨1,by decide⟩
  · op_index
    apply Verification.range16_contains
    simpa [Airbender.Expression.eval,Verification.environment,rangeValues,Arithmetic.limbBase] using
      range_bounds mode s args (result mode rom args) pcFits ⟨2,by decide⟩
  · apply source_table_member rom _ 0
    obtain ⟨index,member⟩ := clear_row rom args
    exact ⟨index,(clear_query mode s args _).trans
      (congrArg (fun row : Vector Nat 9 => row.toList.map (fun n : Nat => (n : F))) member)⟩
  · exact source_table_member rom _ 1 (source_data_found rom mode s args conditions)

end Airbender.Compiler.CPUCompleteness.SubwordMemory
