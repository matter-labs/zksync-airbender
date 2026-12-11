module
public import Proven.Bigint.Construction.Equations
public import Proven.Bigint.Construction.Pooled
public import Proven.Bigint.Construction.Ranges
public import Proven.Bigint.Construction.Clocks

@[expose] public section
namespace Airbender.Bigint.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
local notation "F" => ZMod babyBearModulus

theorem core_lookups (args : Arguments) (valid : Valid args) :
    ∀ query ∈ FlatOperation.lookups (importedConstraints (setupTable (p := babyBearModulus))),
      query.Contains (Verification.environment (assignment args)) := by
  intro query member
  obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
  have count : i < 95 := by simpa only [lookup_count] using bound
  by_cases high : i < 16
  · exact (word_ranges args setupTable ⟨i,high⟩).1
  by_cases selected : i < 32
  · have index : 16+(i-16) = i := by omega
    simpa only [index] using (word_ranges args setupTable ⟨i-16,by omega⟩).2
  by_cases pointers : i < 34
  · have index : 32+(i-32) = i := by omega
    simpa only [index] using pointer_clocks args valid ⟨i-32,by omega⟩
  by_cases leftByte : i < 50
  · have index : 34+(i-34) = i := by omega
    simpa only [index] using (byte_pooled args ⟨i-34,by omega⟩).1
  by_cases rightByte : i < 66
  · have index : 50+(i-50) = i := by omega
    simpa only [index] using (byte_pooled args ⟨i-50,by omega⟩).2
  · have index : 66+(i-66) = i := by omega
    simpa only [index] using carry_pooled args ⟨i-66,by omega⟩

/-- Every imported assertion and lookup, including all nineteen full two-limb
    clock comparisons, follows from the architectural inputs and capacities. -/
theorem source_holds (args : Arguments) (valid : Valid args) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment args)) (clockConstraints setupTable) := by
  apply Verification.holds_append
  · exact FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr ⟨equations args setupTable, core_lookups args valid⟩
  · apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    refine ⟨?_, timestamp_lookups args valid⟩
    intro equation member
    change equation ∈ ([] : List (Expression F)) at member
    cases member

end Airbender.Bigint.Construction
