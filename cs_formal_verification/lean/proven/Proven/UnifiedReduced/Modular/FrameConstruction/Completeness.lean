module
public import Proven.UnifiedReduced.Modular.FrameConstruction.CompleteEquations
public import Proven.UnifiedReduced.Modular.FrameConstruction.Ranges
public import Proven.UnifiedReduced.Modular.FrameConstruction.Pooled
public import Proven.UnifiedReduced.Modular.FrameConstruction.Clocks
public import Proven.UnifiedReduced.Modular.NativeCompleteness

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem Parameters.lookups (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32) (rom : Nat → BitVec 32) :
    ∀ lookup ∈ FlatOperation.lookups (Construction.operations profile rom),
      lookup.Contains (Verification.environment (s.frame.apply (Construction.assignment op a b old))) := by
  cases profile
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 18 := bound
    by_cases small : i < 13
    · exact babyBear_ranges s pcFits op a b old _ ⟨i, small⟩
    · have offset : 13 + (i - 13) = i := by omega
      simpa only [pooledLookup, offset, Construction.operations] using
        pooled .babyBear rom ⟨i - 13, by omega⟩ op a b old s.frame
  · intro lookup member
    obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
    have high : i < 20 := bound
    by_cases small : i < 15
    · exact proth120_ranges s pcFits op a b old _ ⟨i, small⟩
    · have offset : 15 + (i - 15) = i := by omega
      simpa only [pooledLookup, offset, Construction.operations] using
        pooled .proth120 rom ⟨i - 15, by omega⟩ op a b old s.frame

/-- Construct every source assertion and lookup with the actual architectural frame.
    Its premises are PC capacity, clock capacity/alignment, and strict access history. -/
theorem Parameters.source (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val)
    (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32) (rom : Nat → BitVec 32) :
    FlatOperation.ConstraintsHoldFlat
      (Verification.environment (s.frame.apply (Construction.assignment op a b old)))
      (Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply Verification.holds_append
  · apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    refine ⟨?_, s.lookups pcFits profile op a b old rom⟩
    cases profile
    · exact s.equations .babyBear op a b old (Setup.tableWith rom)
    · exact s.equations .proth120 op a b old (Proth120.tableWith rom)
  · exact s.clocks aligned fits earlier op a b old

/-- Both native scalar circuits admit the constructed row at arbitrary admissible PC,
    register indices and access times, preserving the exact guest arithmetic result. -/
theorem Parameters.native (s : Parameters) (pcFits : s.pc + 4 < 4294967296)
    (aligned : s.time % 4 = 0) (fits : s.time + 4 < 524288 * 524288)
    (earlier : ∀ i, s.previous i < s.time + i.val)
    (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32) (rom : Nat → BitVec 32) :
    let logical := s.frame.apply (Construction.assignment op a b old)
    ∃ physical, Construction.NativeGates profile logical physical ∧
      FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
        (Construction.operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) ∧
      logical 4 = 1 ∧
      (wordAt logical 36).toBitVec = a ∧ (wordAt logical 42).toBitVec = b ∧
      (wordAt logical 48).toBitVec = old ∧ (wordAt logical 50).toBitVec = RV.mopVal op.rvOp a b old := by
  have holds := s.source pcFits aligned fits earlier profile op a b old rom
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have equations := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  have active : s.frame.apply (Construction.assignment (p := profile.modulus) op a b old) 4 = 1 := by
    cases op <;> rfl
  have words := Construction.words (p := profile.modulus) op a b old
  cases profile
  · obtain ⟨physical, native⟩ := NativeExtension.Unified.native_of_equations (Setup.tableWith rom) _ equations
    exact ⟨physical, native, holds, active, words⟩
  · exact ⟨Proth120.Completeness.physical _,
      Proth120.Completeness.arithmetic (Proth120.tableWith rom) _ equations, holds, active, words⟩

end Airbender.UnifiedReduced.Modular.FrameConstruction
