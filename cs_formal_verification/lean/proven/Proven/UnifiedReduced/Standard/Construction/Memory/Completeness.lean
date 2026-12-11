module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Frame
public import Proven.UnifiedReduced.Standard.Construction.Memory.Pooled
public import Proven.UnifiedReduced.Standard.Construction.Memory.Ranges
public import Proven.UnifiedReduced.Modular.FrameConstruction.Completeness

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem lookups (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (profile : Profile) (store : Bool) (args : Arguments) (rom : Nat → BitVec 32)
    (wordAligned : address args % 4 = 0) :
    ∀ lookup ∈ FlatOperation.lookups (Modular.Construction.operations profile rom),
      lookup.Contains (Verification.environment (assignment profile store rom s args)) := by
  cases profile
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 18 := bound
    by_cases small : i < 13
    · exact babyBear_ranges s pcFits store rom args _ ⟨i, small⟩
    · have offset : 13 + (i - 13) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .babyBear store rom s args wordAligned ⟨i - 13, by omega⟩
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 20 := bound
    by_cases small : i < 15
    · exact proth120_ranges s pcFits store rom args _ ⟨i, small⟩
    · have offset : 15 + (i - 15) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .proth120 store rom s args wordAligned ⟨i - 15, by omega⟩

/-- Full source and timestamp construction for the word loads and stores,
    with arbitrary architectural frame and full-width input words, in both hosts. -/
theorem source_holds (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile)
    (store : Bool) (args : Arguments) (rom : Nat → BitVec 32)
    (wordAligned : address args % 4 = 0) (writable : store = true → profile.romLimbs * 65536 ≤ address args) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment profile store rom s args))
      (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply Verification.holds_append
  · apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    refine ⟨?_, lookups s pcFits profile store args rom wordAligned⟩
    cases profile
    · exact equations .babyBear store rom s args wordAligned writable (Setup.tableWith rom)
    · exact equations .proth120 store rom s args wordAligned writable (Proth120.tableWith rom)
  · exact clocks profile store rom s args aligned fits earlier

/-- Extend the constructed word-memory row into each actual native scalar capture. -/
theorem native (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile)
    (store : Bool) (args : Arguments) (rom : Nat → BitVec 32)
    (wordAligned : address args % 4 = 0) (writable : store = true → profile.romLimbs * 65536 ≤ address args) :
    ∃ physical, Modular.Construction.NativeGates profile (assignment profile store rom s args) physical ∧
      FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment profile store rom s args))
        (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  have holds := source_holds s pcFits aligned fits earlier profile store args rom wordAligned writable
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have eqs := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  cases profile
  · obtain ⟨physical, scalar⟩ := NativeExtension.Unified.native_of_equations (Setup.tableWith rom) _ eqs
    exact ⟨physical, scalar, holds⟩
  · exact ⟨Proth120.Completeness.physical _,
      Proth120.Completeness.arithmetic (Proth120.tableWith rom) _ eqs, holds⟩

end Airbender.UnifiedReduced.Standard.Construction.Memory
