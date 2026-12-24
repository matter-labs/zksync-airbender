module
public import Proven.UnifiedReduced.Caller.Construction.Pooled
public import Proven.UnifiedReduced.Caller.Construction.Ranges
public import Proven.UnifiedReduced.Caller.Construction.Clocks

@[expose] public section
namespace Airbender.UnifiedReduced.Caller.Construction
open Standard Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem lookups (s : Parameters) (csr : Nat) (csrBound : csr < 65536)
    (pcFits : s.pc+4 < 4294967296) (rom : Nat → BitVec 32) :
    ∀ q ∈ FlatOperation.lookups (UnifiedReduced.importedConstraints (Setup.tableWith (p := babyBearModulus) rom)),
      q.Contains (Verification.environment ((frame s csr).apply assignment)) := by
  intro q member
  obtain ⟨⟨i,bound⟩,rfl⟩ := List.mem_iff_get.mp member
  have high : i < 18 := bound
  by_cases small : i < 13
  · exact ranges s csr csrBound pcFits _ ⟨i,small⟩
  · have offset : 13+(i-13) = i := by omega
    simpa only [pooledLookup,offset] using pooled rom ⟨i-13,by omega⟩ (frame s csr)

/-- Every caller equation and lookup is constructed from its PC, actual access
    clocks and full CSR identifier. The virtual predecessor is the empty request. -/
theorem source_holds (s : Parameters) (csr : Nat) (csrBound : csr < 65536)
    (virtual : s.previous 1 = 0) (pcFits : s.pc+4 < 4294967296)
    (aligned : s.time%4 = 0) (fits : s.time+4 < 524288*524288)
    (earlier : ∀ i, s.previous i < s.time+i.val) (rom : Nat → BitVec 32) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment ((frame s csr).apply assignment))
      (UnifiedReduced.importedConstraints (Setup.tableWith (p := babyBearModulus) rom) ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply Verification.holds_append
  · exact FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
      ⟨equations (frame s csr) (frame_valid s csr) (virtual_zero s csr virtual) _,lookups s csr csrBound pcFits rom⟩
  · exact clocks s csr aligned fits earlier assignment

end Airbender.UnifiedReduced.Caller.Construction
