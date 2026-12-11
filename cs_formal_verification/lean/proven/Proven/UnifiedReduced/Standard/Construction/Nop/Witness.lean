module
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop.Witness
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile _ := 0
  mem _ := 0
  rom address := if address = 65532 then 0x33 else 0

def time : Nat := 524284

/-- The second and third ports follow the earlier accesses to the same x0 cell. -/
def previous : Fin 3 → Nat := ![0, time, time + 1]

/-- A nonempty native no-op row crosses both the PC and timestamp limb boundaries;
    all three register ports alias x0 with the correct within-row predecessor clocks. -/
theorem native_row :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  apply native_row_exists before time previous (.op .add 0 0 0)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · kernel_rfl
  · kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Nop.Witness
