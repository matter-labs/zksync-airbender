module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Row
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory.Witness
set_option warningAsError true
set_option maxRecDepth 32768

def loadBefore : RV.State where
  pc := 65532
  regFile r := if r = 9 then 0x89abcdef else 0
  mem a := if a = 0 then 0x01 else if a = 1 then 0xef else if a = 2 then 0xcd else if a = 3 then 0xab else 0
  rom a := if a = 0 then 0x12 else if a = 1 then 0x34 else if a = 2 then 0x56 else if a = 3 then 0x78
    else if a = 65532 then 0x83 else if a = 65533 then 0x24 else if a = 65534 then 0x03 else 0

def storeBefore : RV.State where
  pc := 65532
  regFile r := if r = 6 then 524288 else if r = 7 then 0x12345678 else 0
  mem a := if a = 524288 then 0xef else if a = 524289 then 0xbe else if a = 524290 then 0xad else if a = 524291 then 0xde else 0
  rom a := if a = 65532 then 0x23 else if a = 65533 then 0x20 else if a = 65534 then 0x73 else 0

theorem load_row : ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV loadBefore))
      (Proth120.Decoded loadBefore)) (physical : GKRAddress → ZMod proth120Modulus),
    Proth120.NativeArithmetic physical (logical loadBefore 524284 (fun _ => 0) false 9 6 0 0 0xabcdef01) ∧
    Proth120.NativeLookupsMatched rows.generic physical := by
  exact native_row_exists loadBefore 524284 (fun _ => 0) false 9 6 0 0 0xabcdef01
    (by decide) (by decide) (by decide) (by decide) (by intro i; omega) (by kernel_rfl) (by decide) (by decide)

theorem store_row : ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV storeBefore))
      (Proth120.Decoded storeBefore)) (physical : GKRAddress → ZMod proth120Modulus),
    Proth120.NativeArithmetic physical (logical storeBefore 524284 (fun _ => 0) true 0 6 7 0 0xdeadbeef) ∧
    Proth120.NativeLookupsMatched rows.generic physical := by
  exact native_row_exists storeBefore 524284 (fun _ => 0) true 0 6 7 0 0xdeadbeef
    (by decide) (by decide) (by decide) (by decide) (by intro i; omega) (by kernel_rfl) (by decide) (by decide)

/-- A ROM load refreshes the independently supplied shadow-RAM word; its guest
    output comes from ROM. Both limb boundaries and the clock low limb carry. -/
theorem load_words :
    logical loadBefore 524284 (fun _ => 0) false 9 6 0 0 0xabcdef01 42 = 0xef01 ∧
    logical loadBefore 524284 (fun _ => 0) false 9 6 0 0 0xabcdef01 43 = 0xabcd ∧
    logical loadBefore 524284 (fun _ => 0) false 9 6 0 0 0xabcdef01 50 = 0x3412 ∧
    logical loadBefore 524284 (fun _ => 0) false 9 6 0 0 0xabcdef01 51 = 0x7856 := by
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

end Airbender.UnifiedReduced.Standard.Construction.Memory.Witness
