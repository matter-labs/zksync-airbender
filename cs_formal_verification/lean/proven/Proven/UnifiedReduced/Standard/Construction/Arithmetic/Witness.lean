module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic.Witness
set_option warningAsError true
set_option maxRecDepth 32768

def before : RV.State where
  pc := 65532
  regFile r := if r = 6 ∨ r = 7 then 4294967295 else if r = 9 then 0x12345678 else 0
  mem _ := 0
  rom address := if address = 65532 then 0xb3 else if address = 65533 then 0x04
    else if address = 65534 then 0x73 else 0

def time : Nat := 524284
def previous (_ : Fin 3) : Nat := 0

/-- Full native ADD witnesses for maximal input words, with PC and clock carries.
    No accepted row, supplied public relation, or native witness is a premise. -/
theorem native_row :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logicalFor before time previous .add 9 6 7 0) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  apply native_row_complete before time previous .add 9 6 7 0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    change 0 < 524284 + i.val
    omega
  · kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic.Witness
