module
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Honor the native decoder's x0 preprocessing before choosing the row recipe. -/
def logicalFor (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg) : Nat → ZMod proth120Modulus :=
  if rd = 0 then Standard.Construction.Nop.logical before time previous
  else logical before time previous op rd rs1 rs2

/-- Every decoded modular instruction constructs its actual native scalar gates,
    all 29 lookup operands, and their public relation, including destination x0. -/
theorem native_row_complete (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp rd rs1 rs2)) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logicalFor before time previous op rd rs1 rs2) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  by_cases zero : rd = 0
  · subst rd
    have fields : Proth120.decoderFields (.mop op.rvOp 0 rs1 rs2) = some rvNopFields := by kernel_rfl
    simpa only [logicalFor, ↓reduceIte] using
      Standard.Construction.Nop.native_row_exists before time previous (.mop op.rvOp 0 rs1 rs2)
        pcFits aligned fits earlier fetched fields
  · simpa only [logicalFor, zero, ↓reduceIte] using
      native_row_exists before time previous op rd rs1 rs2 zero pcFits aligned fits earlier fetched

end Airbender.UnifiedReduced.Modular.FrameConstruction
