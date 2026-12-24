module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Completeness

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (rd rs1 rs2 : RV.Reg) : Parameters where
  pc := before.pc.toNat
  time := time
  registers := ![rs1, rs2, rd]
  previous := previous

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg) : Nat → ZMod proth120Modulus :=
  (parameters before time previous rd rs1 rs2).frame.apply
    (Construction.assignment op (before.getReg rs1) (before.getReg rs2) (before.getReg rd))

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg)
    (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp rd rs1 rs2)) :
    Proth120.Decoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous op rd rs1 rs2)) := by
  refine ⟨.mop op.rvOp rd rs1 rs2,
    ⟨.machine, rs1, rs2, rd, ⟨0,0⟩, Construction.decoderMask op, 0⟩, fetched, ?_, ?_⟩
  · cases op <;> simp only [Proth120.decoderFields, rvDecoderFields, Opcode.rvOp,
      rvNopWrite, nonzero, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · cases op <;> kernel_rfl

/-- A decoded modular RV instruction constructs all actual Proth120 gates and all 29
    lookup operands at its architectural PC, register indices, and access clocks. -/
theorem native_row (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg)
    (nonzero : rd ≠ 0)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp rd rs1 rs2))
    (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before)) (Proth120.Decoded before))
    (complete : Proth120.Completeness.PublicRowsComplete rows) :
    ∃ physical, Proth120.NativeArithmetic physical (logical before time previous op rd rs1 rs2) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  apply Proth120.Completeness.row complete
  · exact (parameters before time previous rd rs1 rs2).source pcFits aligned fits earlier .proth120 op
      (before.getReg rs1) (before.getReg rs2) (before.getReg rd) (Trace.ROM.wordsRV before)
  · intro _
    exact decoded before time previous op rd rs1 rs2 nonzero fetched

end Airbender.UnifiedReduced.Modular.FrameConstruction
