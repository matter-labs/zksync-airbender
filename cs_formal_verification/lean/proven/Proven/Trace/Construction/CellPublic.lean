module
public import Human.Trace.UnifiedReduced.Proth120NativeTrace

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Public decoder membership depends on the ROM and PC, not on mutable state. -/
theorem decoded_congr (left right : RV.State) (rom : left.rom = right.rom) (pc : left.pc = right.pc)
    (query : Vector Proth120.F 9) : Proth120.Decoded left query ↔ Proth120.Decoded right query := by
  simp only [Proth120.Decoded, rom, pc]

def transportRows {setup otherSetup : Table Proth120.F (fields 10)}
    {decode otherDecode : Vector Proth120.F 9 → Prop}
    (rows : Proth120.PublicLookupRows setup decode) (setupEq : setup = otherSetup)
    (convert : ∀ v, decode v → otherDecode v) : Proth120.PublicLookupRows otherSetup otherDecode where
  generic := rows.generic
  pooled := by
    intro v member zero
    subst otherSetup
    exact rows.pooled v member zero
  decoder := fun v member => convert v (rows.decoder v member)

theorem public_decoded_congr (left right : RV.State) (rom : left.rom = right.rom) (pc : left.pc = right.pc)
    (read : Bool) (query : Vector Proth120.F 9) :
    Proth120.PublicDecode left read query ↔ Proth120.PublicDecode right read query := by
  simp only [Proth120.PublicDecode, Proth120.CSRDecoded, Proth120.Decoded, rom, pc]

theorem ordinary_native {before : RV.State} {w : Nat → Proth120.F} {read : Bool}
    (notRead : read = false)
    (native : ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (ROM.wordsRV before)) (Proth120.Decoded before))
      (physical : GKRAddress → Proth120.F), Proth120.NativeArithmetic physical w ∧ Proth120.NativeLookupsMatched rows.generic physical) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (ROM.wordsRV before)) (Proth120.PublicDecode before read))
      (physical : GKRAddress → Proth120.F), Proth120.NativeArithmetic physical w ∧ Proth120.NativeLookupsMatched rows.generic physical := by
  obtain ⟨oldRows, physical, arithmetic, matched⟩ := native
  let rows : Proth120.PublicLookupRows (Proth120.tableWith (ROM.wordsRV before)) (Proth120.PublicDecode before read) :=
    transportRows oldRows rfl (fun _ h => Or.inl ⟨notRead, h⟩)
  exact ⟨rows, physical, arithmetic, matched⟩

end Airbender.Trace.Construction.CellRow
