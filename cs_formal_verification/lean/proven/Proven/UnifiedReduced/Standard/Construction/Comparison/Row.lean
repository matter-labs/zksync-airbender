module
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Completeness
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Comparison
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def Mode.secondRegister (mode : Mode) (rs2 : RV.Reg) : RV.Reg := if mode.immediate then 0 else rs2

def Mode.instruction (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) : RV.Instr :=
  match mode with
  | .slt => .op .slt rd rs1 rs2 | .sltu => .op .sltu rd rs1 rs2
  | .slti => .opImm .slt rd rs1 immediate | .sltiu => .opImm .sltu rd rs1 immediate

def fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) : Trace.DecoderData Trace.UnifiedFamily :=
  ⟨.machine, rs1, mode.secondRegister rs2, rd,
    if mode.immediate then Airbender.Arithmetic.Word.ofBitVec immediate else ⟨0,0⟩, 4096, mode.tag⟩

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) : Modular.FrameConstruction.Parameters :=
  Modular.FrameConstruction.parameters before time previous rd rs1 (mode.secondRegister rs2)

def arguments (before : RV.State) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) : Arguments :=
  ⟨before.getReg rs1, before.getReg rs2, before.getReg rd, immediate⟩

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) : Nat → ZMod proth120Modulus :=
  assignment .proth120 mode (parameters before time previous mode rd rs1 rs2) (arguments before rd rs1 rs2 immediate)

theorem decoder_fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) (nonzero : rd ≠ 0) :
    Proth120.decoderFields (mode.instruction rd rs1 rs2 immediate) = some (fields mode rd rs1 rs2 immediate) := by
  cases mode <;> simp only [Mode.instruction, Proth120.decoderFields, rvDecoderFields,
    rvNopWrite, rvWordFields, JumpBranchSlt.rvDecoderFields, ShiftBinop.rvDecoderFields,
    nonzero, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 immediate)) :
    Proth120.Decoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous mode rd rs1 rs2 immediate)) := by
  refine ⟨_, fields mode rd rs1 rs2 immediate, fetched, decoder_fields mode rd rs1 rs2 immediate nonzero, ?_⟩
  cases mode <;> kernel_rfl

theorem decoder_mask (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 immediate))
    (v : Vector (ZMod proth120Modulus) 9) (member : Proth120.Decoded before v) : v[8] ≠ 0 := by
  obtain ⟨instruction, data, fetch, metadata, query⟩ := member
  rw [fetched] at fetch
  obtain rfl := Option.some.inj fetch
  rw [decoder_fields mode rd rs1 rs2 immediate nonzero] at metadata
  obtain rfl := Option.some.inj metadata
  rw [query]
  change (4096 : ZMod proth120Modulus) ≠ 0
  decide +kernel

/-- Construct the complete native comparison row and its public relation. -/
theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) (nonzero : rd ≠ 0)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 immediate)) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous mode rd rs1 rs2 immediate) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (Proth120.Decoded before) (Modular.FrameConstruction.setup_tag _)
    (decoder_mask before mode rd rs1 rs2 immediate nonzero fetched)
  refine ⟨rows, ?_⟩
  apply Proth120.Completeness.row (Proth120.Completeness.publicRows_complete _ _ _ _)
  · exact source_holds (parameters before time previous mode rd rs1 rs2) pcFits aligned fits earlier
      .proth120 mode (arguments before rd rs1 rs2 immediate) (Trace.ROM.wordsRV before)
  · intro _
    exact decoded before time previous mode rd rs1 rs2 immediate nonzero fetched

end Airbender.UnifiedReduced.Standard.Construction.Comparison
