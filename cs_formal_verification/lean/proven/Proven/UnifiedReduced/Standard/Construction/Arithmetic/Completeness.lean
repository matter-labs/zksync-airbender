module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Pooled
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Ranges
public import Proven.UnifiedReduced.Modular.FrameConstruction.Completeness
public import Proven.Trace.Construction.Word

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem lookups (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (profile : Profile) (mode : Mode) (args : Arguments) (rom : Nat → BitVec 32) :
    ∀ lookup ∈ FlatOperation.lookups (Modular.Construction.operations profile rom),
      lookup.Contains (Verification.environment (s.frame.apply (assignment mode s.pc args))) := by
  cases profile
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 18 := bound
    by_cases small : i < 13
    · exact babyBear_ranges s pcFits mode args _ ⟨i, small⟩
    · have offset : 13 + (i - 13) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .babyBear rom ⟨i - 13, by omega⟩ mode s args
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 20 := bound
    by_cases small : i < 15
    · exact proth120_ranges s pcFits mode args _ ⟨i, small⟩
    · have offset : 15 + (i - 15) = i := by omega
      simpa only [pooledLookup, offset, Modular.Construction.operations] using
        pooled .proth120 rom ⟨i - 15, by omega⟩ mode s args

theorem source_holds (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile) (mode : Mode) (args : Arguments) (rom : Nat → BitVec 32) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (s.frame.apply (assignment mode s.pc args)))
      (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply Verification.holds_append
  · apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    refine ⟨?_, lookups s pcFits profile mode args rom⟩
    cases profile
    · exact equations .babyBear mode s args (by omega) (Setup.tableWith rom)
    · exact equations .proth120 mode s args (by omega) (Proth120.tableWith rom)
  · exact s.clocks_for aligned fits earlier (assignment mode s.pc args)

/-- All six arithmetic instruction forms construct native gates and every source/clock lookup in both hosts. -/
theorem native (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val) (profile : Profile) (mode : Mode) (args : Arguments) (rom : Nat → BitVec 32) :
    ∃ physical, Modular.Construction.NativeGates profile (s.frame.apply (assignment mode s.pc args)) physical ∧
      FlatOperation.ConstraintsHoldFlat (Verification.environment (s.frame.apply (assignment mode s.pc args)))
        (Modular.Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  have holds := source_holds s pcFits aligned fits earlier profile mode args rom
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have eqs := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  cases profile
  · obtain ⟨physical, scalar⟩ := NativeExtension.Unified.native_of_equations (Setup.tableWith rom) _ eqs
    exact ⟨physical, scalar, holds⟩
  · exact ⟨Proth120.Completeness.physical _,
      Proth120.Completeness.arithmetic (Proth120.tableWith rom) _ eqs, holds⟩

/-- The constructed destination is the full RV32 result, with no reduction of the input words. -/
theorem result_word {p : Nat} [CircuitField p] (mode : Mode) (s : Parameters) (args : Arguments) :
    (Modular.wordAt (s.frame.apply (assignment (p := p) mode s.pc args)) 50).toBitVec =
      BitVec.ofNat 32 (result mode s.pc args) := by
  have encoding : Modular.wordAt (s.frame.apply (assignment (p := p) mode s.pc args)) 50 =
      Trace.Construction.WordEncoding.word (p := p) (result mode s.pc args) := by
    cases mode <;> rfl
  rw [encoding]
  exact Trace.Construction.WordEncoding.toBitVec _ (result_bound mode s.pc args)

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
