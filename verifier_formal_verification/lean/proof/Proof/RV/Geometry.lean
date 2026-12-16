module
public import Machine.State

@[expose] public section

/-! The ROM sizes as facts, for arithmetic on `ROM_END g` for any ROM geometry `g` without unfolding it. -/

namespace RV

/-- The ROM is at most 4 MiB in every geometry. -/
theorem rom_end_le (g : RomGeometry) : ROM_END g ≤ 0x400000 := by cases g <;> decide

/-- The ROM ends on a word boundary: an aligned access is wholly in ROM or wholly in RAM. -/
theorem rom_end_mod4 (g : RomGeometry) : ROM_END g % 4 = 0 := by cases g <;> decide

end RV
