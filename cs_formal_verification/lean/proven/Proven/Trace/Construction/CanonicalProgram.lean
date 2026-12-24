module
public import Human.Helpers.Decoder.CanonicalProgram
public import Proven.Trace.Construction.UnifiedPublicSetup

@[expose] public section
namespace Airbender.CanonicalProgram
open Trace Compiler
set_option warningAsError true

theorem image (initial : RV.State) (textWords : Nat) :
    rvMachineProgramImage .unified initial (addresses textWords) = some (program initial textWords) := rfl

theorem address_mem (textWords : Nat) (pc : BitVec 32)
    (bounded : pc.toNat < 4*textWords) (aligned : pc.toNat % 4 = 0) : pc ∈ addresses textWords := by
  apply List.mem_map.mpr
  refine ⟨pc.toNat / 4, List.mem_range.mpr (by omega), ?_⟩
  apply BitVec.eq_of_toNat_eq
  change (4 * (pc.toNat / 4)) % 4294967296 = pc.toNat
  rw [show 4 * (pc.toNat / 4) = pc.toNat by omega, Nat.mod_eq_of_lt pc.isLt]

theorem bound (initial : RV.State) (textWords : Nat) (capacity : textWords ≤ NativePublicSetup.decoderCapacity) :
    NativePublicSetup.Bound initial (program initial textWords) (NativePublicSetup.rows initial (program initial textWords)) := by
  apply Trace.Construction.UnifiedPublicSetup.bound_of_image (image initial textWords)
  calc
    (program initial textWords).length ≤ (addresses textWords).length := List.length_filterMap_le _ _
    _ = textWords := by simp [addresses]
    _ ≤ NativePublicSetup.decoderCapacity := capacity

end Airbender.CanonicalProgram
