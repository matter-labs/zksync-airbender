module
public import Proven.UnifiedReduced.Standard.Construction.Nop.Pooled
public import Proven.UnifiedReduced.Standard.Construction.Nop.Ranges
public import Proven.UnifiedReduced.Modular.FrameConstruction.Completeness

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem lookups (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (profile : Profile) (rom : Nat → BitVec 32) :
    ∀ lookup ∈ FlatOperation.lookups (Modular.Construction.operations profile rom),
      lookup.Contains (Verification.environment (s.frame.apply assignment)) := by
  cases profile
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 18 := bound
    by_cases small : i < 13
    · exact babyBear_ranges s pcFits _ ⟨i, small⟩
    · have offset : 13 + (i - 13) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .babyBear rom ⟨i - 13, by omega⟩ s.frame
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 20 := bound
    by_cases small : i < 15
    · exact proth120_ranges s pcFits _ ⟨i, small⟩
    · have offset : 15 + (i - 15) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .proth120 rom ⟨i - 15, by omega⟩ s.frame

theorem source_holds (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile) (rom : Nat → BitVec 32) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (s.frame.apply assignment))
      (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply Verification.holds_append
  · apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    refine ⟨?_, lookups s pcFits profile rom⟩
    cases profile
    · exact equations .babyBear s.frame (s.valid .babyBear) (Setup.tableWith rom)
    · exact equations .proth120 s.frame (s.valid .proth120) (Proth120.tableWith rom)
  · exact s.clocks_for aligned fits earlier assignment

/-- An ordinary ADD no-op has native gates and all source/clock lookups in both hosts. -/
theorem native (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile) (rom : Nat → BitVec 32) :
    ∃ physical, Modular.Construction.NativeGates profile (s.frame.apply assignment) physical ∧
      FlatOperation.ConstraintsHoldFlat (Verification.environment (s.frame.apply assignment))
        (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  have holds := source_holds s pcFits aligned fits earlier profile rom
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have eqs := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  cases profile
  · obtain ⟨physical, scalar⟩ := NativeExtension.Unified.native_of_equations (Setup.tableWith rom) _ eqs
    exact ⟨physical, scalar, holds⟩
  · exact ⟨Proth120.Completeness.physical _,
      Proth120.Completeness.arithmetic (Proth120.tableWith rom) _ eqs, holds⟩

end Airbender.UnifiedReduced.Standard.Construction.Nop
