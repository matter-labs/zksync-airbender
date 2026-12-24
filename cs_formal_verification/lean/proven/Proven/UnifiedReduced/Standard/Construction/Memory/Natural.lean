module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Data

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
set_option warningAsError true

theorem address_bound (args : Arguments) : address args < 4294967296 := Nat.mod_lt _ (by decide)

theorem rom_bit (profile : Profile) (args : Arguments) : romBit profile args = 0 ∨ romBit profile args = 1 := by
  unfold romBit
  split <;> simp

theorem address_low_aligned (args : Arguments) (aligned : address args % 4 = 0) :
    address args % 65536 % 4 = 0 := by omega

theorem address_quarters (args : Arguments) (aligned : address args % 4 = 0) :
    4 * (address args % 65536 / 4) = address args % 65536 := by
  have h := address_low_aligned args aligned
  omega

theorem store_ram (profile : Profile) (args : Arguments)
    (writable : profile.romLimbs * 65536 ≤ address args) : romBit profile args = 0 := by
  have high : profile.romLimbs ≤ address args / 65536 := by omega
  simp only [romBit, ite_eq_right (by omega : ¬address args / 65536 < profile.romLimbs)]

def regionCode (profile : Profile) (args : Arguments) : Nat :=
  65536 * romBit profile args + address args / 65536 - profile.romLimbs

theorem region_sub (profile : Profile) (args : Arguments) :
    profile.romLimbs ≤ 65536 * romBit profile args + address args / 65536 := by
  have limit : profile.romLimbs ≤ 65536 := by cases profile <;> decide
  by_cases h : address args / 65536 < profile.romLimbs
  · rw [show romBit profile args = 1 from ite_eq_left h]
    omega
  · rw [show romBit profile args = 0 from ite_eq_right h]
    omega

theorem region_bound (profile : Profile) (args : Arguments) : regionCode profile args < 65536 := by
  have small := address_bound args
  have limit : profile.romLimbs ≤ 65536 := by cases profile <;> decide
  unfold regionCode
  by_cases h : address args / 65536 < profile.romLimbs
  · rw [show romBit profile args = 1 from ite_eq_left h]
    omega
  · rw [show romBit profile args = 0 from ite_eq_right h]
    omega

theorem region_field (profile : Profile) (args : Arguments) :
    (regionCode profile args : ZMod profile.modulus) =
      65536 * (romBit profile args : Nat) + (address args / 65536 : Nat) - (profile.romLimbs : Nat) := by
  rw [regionCode, Nat.cast_sub (region_sub profile args)]
  push_cast
  rfl

end Airbender.UnifiedReduced.Standard.Construction.Memory
