module
public import Proven.UnifiedReduced.Standard.Construction.Control.Completeness
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def Mode.firstRegister (mode : Mode) (rs1 : RV.Reg) : RV.Reg := if mode.family = .jal then 0 else rs1
def Mode.secondRegister (mode : Mode) (rs2 : RV.Reg) : RV.Reg := if mode.family = .branch then rs2 else 0
def Mode.destination (mode : Mode) (rd : RV.Reg) : RV.Reg := if mode.family = .branch then 0 else rd

def Mode.instruction (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : RV.Instr :=
  match mode with
  | .jal => .jal rd offset | .jalr => .jalr rd rs1 offset
  | _ => .branch mode.condition rs1 rs2 offset

def zeroDestination (mode : Mode) (rd : RV.Reg) : Bool := decide (mode.destination rd = 0)

def mask (family : Family) (zero : Bool) : Nat := match family with
  | .jal => 1024 + if zero then 16384 else 0
  | .jalr => 2048 + if zero then 16384 else 0
  | .branch => 24576

def fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Trace.DecoderData Trace.UnifiedFamily :=
  ⟨.machine, mode.firstRegister rs1, mode.secondRegister rs2, mode.destination rd,
    Airbender.Arithmetic.Word.ofBitVec offset, mask mode.family (zeroDestination mode rd), mode.tag⟩

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) : Modular.FrameConstruction.Parameters :=
  Modular.FrameConstruction.parameters before time previous (mode.destination rd)
    (mode.firstRegister rs1) (mode.secondRegister rs2)

def arguments (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Arguments :=
  ⟨before.getReg rs1, before.getReg rs2, before.getReg (mode.destination rd), offset⟩

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Nat → ZMod proth120Modulus :=
  assignment .proth120 mode (zeroDestination mode rd) (parameters before time previous mode rd rs1 rs2)
    (arguments before mode rd rs1 rs2 offset)

theorem decoder_fields (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) :
    Proth120.decoderFields (mode.instruction rd rs1 rs2 offset) = some (fields mode rd rs1 rs2 offset) := by
  cases mode <;> by_cases zero : rd = 0#5
  all_goals simp [Mode.instruction, Proth120.decoderFields, rvDecoderFields, rvNopWrite, rvWordFields,
    JumpBranchSlt.rvDecoderFields, jumpFields, fields, Mode.firstRegister, Mode.secondRegister,
    Mode.destination, Mode.family, Mode.condition, Mode.tag, mask, zeroDestination, zero,
    Trace.DecoderData.mapFamily, JumpBranchSlt.Branch.rvFunct3]

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset)) :
    Proth120.Decoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous mode rd rs1 rs2 offset)) := by
  refine ⟨_, fields mode rd rs1 rs2 offset, fetched, decoder_fields mode rd rs1 rs2 offset, ?_⟩
  dsimp only [logical, fields]
  generalize zeroDestination mode rd = zero
  cases mode <;> cases zero <;> kernel_rfl

theorem decoder_mask (before : RV.State) (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (v : Vector (ZMod proth120Modulus) 9) (member : Proth120.Decoded before v) : v[8] ≠ 0 := by
  obtain ⟨instruction, data, fetch, metadata, query⟩ := member
  rw [fetched] at fetch
  obtain rfl := Option.some.inj fetch
  rw [decoder_fields mode rd rs1 rs2 offset] at metadata
  obtain rfl := Option.some.inj metadata
  rw [query]
  change (mask mode.family (zeroDestination mode rd) : ZMod proth120Modulus) ≠ 0
  generalize zeroDestination mode rd = zero
  cases mode <;> cases zero <;> decide +kernel

theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (mode : Mode) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (mode.instruction rd rs1 rs2 offset))
    (targetAligned : target mode (parameters before time previous mode rd rs1 rs2)
      (arguments before mode rd rs1 rs2 offset) % 65536 / 2 % 2 = 0) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous mode rd rs1 rs2 offset) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (Proth120.Decoded before) (Modular.FrameConstruction.setup_tag _)
    (decoder_mask before mode rd rs1 rs2 offset fetched)
  refine ⟨rows, ?_⟩
  apply Proth120.Completeness.row (Proth120.Completeness.publicRows_complete _ _ _ _)
  · exact source_holds (parameters before time previous mode rd rs1 rs2) pcFits aligned fits earlier
      .proth120 mode (zeroDestination mode rd) (arguments before mode rd rs1 rs2 offset)
      (Trace.ROM.wordsRV before) targetAligned
  · intro _
    exact decoded before time previous mode rd rs1 rs2 offset fetched

end Airbender.UnifiedReduced.Standard.Construction.Control
