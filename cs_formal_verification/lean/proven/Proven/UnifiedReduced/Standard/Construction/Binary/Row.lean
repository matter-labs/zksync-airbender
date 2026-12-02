module
public import Proven.UnifiedReduced.Standard.Construction.Binary.Completeness
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Binary
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def Mode.instruction : Mode → RV.Reg → RV.Reg → RV.Reg → RV.Instr
  | .xor, rd, rs1, rs2 => .op .xor rd rs1 rs2
  | .or, rd, rs1, rs2 => .op .or rd rs1 rs2
  | .and, rd, rs1, rs2 => .op .and rd rs1 rs2

def fields (mode : Mode) (rd rs1 rs2 : RV.Reg) : Trace.DecoderData Trace.UnifiedFamily :=
  ⟨.machine, rs1, rs2, rd, ⟨0,0⟩, 65536, mode.tag⟩

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (rd rs1 rs2 : RV.Reg) :
    Modular.FrameConstruction.Parameters := Modular.FrameConstruction.parameters before time previous rd rs1 rs2

def arguments (before : RV.State) (rd rs1 rs2 : RV.Reg) : Arguments :=
  ⟨before.getReg rs1, before.getReg rs2, before.getReg rd⟩

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) : Nat → ZMod proth120Modulus :=
  assignment .proth120 mode (parameters before time previous rd rs1 rs2) (arguments before rd rs1 rs2)

theorem decoder_fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0) :
    Proth120.decoderFields (mode.instruction rd rs1 rs2) = some (fields mode rd rs1 rs2) := by
  cases mode <;> simp only [Mode.instruction, Proth120.decoderFields, rvDecoderFields,
    rvNopWrite, rvWordFields, JumpBranchSlt.rvDecoderFields, ShiftBinop.rvDecoderFields,
    ShiftBinop.instructionFields, nonzero, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2)) :
    Proth120.Decoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous mode rd rs1 rs2)) := by
  refine ⟨_, fields mode rd rs1 rs2, fetched, decoder_fields mode rd rs1 rs2 nonzero, ?_⟩
  cases mode <;> kernel_rfl

theorem decoder_mask (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2))
    (v : Vector (ZMod proth120Modulus) 9) (member : Proth120.Decoded before v) : v[8] ≠ 0 := by
  obtain ⟨instruction, data, fetch, metadata, query⟩ := member
  rw [fetched] at fetch
  obtain rfl := Option.some.inj fetch
  rw [decoder_fields mode rd rs1 rs2 nonzero] at metadata
  obtain rfl := Option.some.inj metadata
  rw [query]
  change (65536 : ZMod proth120Modulus) ≠ 0
  decide +kernel

/-- Construct the complete native binary row and its public relation. -/
theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2)) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous mode rd rs1 rs2) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (Proth120.Decoded before) (Modular.FrameConstruction.setup_tag _)
    (decoder_mask before mode rd rs1 rs2 nonzero fetched)
  refine ⟨rows, ?_⟩
  apply Proth120.Completeness.row (Proth120.Completeness.publicRows_complete _ _ _ _)
  · exact source_holds (parameters before time previous rd rs1 rs2) pcFits aligned fits earlier
      .proth120 mode (arguments before rd rs1 rs2) (Trace.ROM.wordsRV before)
  · intro _
    exact decoded before time previous mode rd rs1 rs2 nonzero fetched

end Airbender.UnifiedReduced.Standard.Construction.Binary
