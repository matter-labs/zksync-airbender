module
public import Proven.UnifiedReduced.Standard.Construction.Control.Frame
public import Proven.UnifiedReduced.Standard.Construction.Control.Pooled
public import Proven.UnifiedReduced.Standard.Construction.Control.Ranges
public import Proven.UnifiedReduced.Modular.FrameConstruction.Completeness

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem lookups (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (profile : Profile) (mode : Mode) (zero : Bool) (args : Arguments) (rom : Nat → BitVec 32) :
    ∀ lookup ∈ FlatOperation.lookups (Modular.Construction.operations profile rom),
      lookup.Contains (Verification.environment (assignment profile mode zero s args)) := by
  cases profile
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 18 := bound
    by_cases small : i < 13
    · exact babyBear_ranges s pcFits mode zero args _ ⟨i, small⟩
    · have offset : 13 + (i - 13) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .babyBear rom mode zero s args pcFits ⟨i - 13, by omega⟩
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 20 := bound
    by_cases small : i < 15
    · exact proth120_ranges s pcFits mode zero args _ ⟨i, small⟩
    · have offset : 15 + (i - 15) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .proth120 rom mode zero s args pcFits ⟨i - 15, by omega⟩

/-- Full source and timestamp construction for the eight control-flow forms,
    with arbitrary architectural frame and full-width input words, in both hosts. -/
theorem source_holds (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile)
    (mode : Mode) (zero : Bool) (args : Arguments) (rom : Nat → BitVec 32)
    (targetAligned : target mode s args % 65536 / 2 % 2 = 0) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment profile mode zero s args))
      (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply Verification.holds_append
  · apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    refine ⟨?_, lookups s pcFits profile mode zero args rom⟩
    cases profile
    · exact equations .babyBear mode zero s args pcFits targetAligned (Setup.tableWith rom)
    · exact equations .proth120 mode zero s args pcFits targetAligned (Proth120.tableWith rom)
  · exact clocks profile mode zero s args aligned fits earlier

/-- Extend the constructed control-flow row into each actual native scalar capture. -/
theorem native (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile)
    (mode : Mode) (zero : Bool) (args : Arguments) (rom : Nat → BitVec 32)
    (targetAligned : target mode s args % 65536 / 2 % 2 = 0) :
    ∃ physical, Modular.Construction.NativeGates profile (assignment profile mode zero s args) physical ∧
      FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment profile mode zero s args))
        (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  have holds := source_holds s pcFits aligned fits earlier profile mode zero args rom targetAligned
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have eqs := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  cases profile
  · obtain ⟨physical, scalar⟩ := NativeExtension.Unified.native_of_equations (Setup.tableWith rom) _ eqs
    exact ⟨physical, scalar, holds⟩
  · exact ⟨Proth120.Completeness.physical _,
      Proth120.Completeness.arithmetic (Proth120.tableWith rom) _ eqs, holds⟩

end Airbender.UnifiedReduced.Standard.Construction.Control
