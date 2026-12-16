module
public import Proven.UnifiedReduced.Standard.Construction.Rotate.Completeness
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Rotate
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def instruction (kind : Fin 4) (rd rs1 : RV.Reg) : RV.Instr := .xorRot (mop kind) rd rs1

def fields (kind : Fin 4) (rd rs1 : RV.Reg) : Trace.DecoderData Trace.UnifiedFamily :=
  ⟨.machine, rs1, rd, rd, ⟨0,0⟩, 65536, 47 + kind.val⟩

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (rd rs1 : RV.Reg) :
    Modular.FrameConstruction.Parameters := Modular.FrameConstruction.parameters before time previous rd rs1 rd

def arguments (before : RV.State) (rd rs1 : RV.Reg) : Arguments :=
  ⟨before.getReg rs1, before.getReg rd, before.getReg rd⟩

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (kind : Fin 4) (rd rs1 : RV.Reg) : Nat → ZMod proth120Modulus :=
  assignment .proth120 kind (parameters before time previous rd rs1) (arguments before rd rs1)

theorem decoder_fields (kind : Fin 4) (rd rs1 : RV.Reg) (nonzero : rd ≠ 0) :
    Proth120.decoderFields (instruction kind rd rs1) = some (fields kind rd rs1) := by
  fin_cases kind <;> simp only [instruction, mop, Proth120.decoderFields, rvDecoderFields,
    rvNopWrite, rvWordFields, JumpBranchSlt.rvDecoderFields, ShiftBinop.rvDecoderFields,
    nonzero, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (kind : Fin 4) (rd rs1 : RV.Reg) (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction kind rd rs1)) :
    Proth120.Decoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous kind rd rs1)) := by
  refine ⟨_, fields kind rd rs1, fetched, decoder_fields kind rd rs1 nonzero, ?_⟩
  fin_cases kind <;> kernel_rfl

theorem decoder_mask (before : RV.State) (kind : Fin 4) (rd rs1 : RV.Reg) (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction kind rd rs1))
    (v : Vector (ZMod proth120Modulus) 9) (member : Proth120.Decoded before v) : v[8] ≠ 0 := by
  obtain ⟨instruction, data, fetch, metadata, query⟩ := member
  rw [fetched] at fetch
  obtain rfl := Option.some.inj fetch
  rw [decoder_fields kind rd rs1 nonzero] at metadata
  obtain rfl := Option.some.inj metadata
  rw [query]
  change (65536 : ZMod proth120Modulus) ≠ 0
  decide +kernel

/-- Construct the complete native XOR-rotate row and its public relation. -/
theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (kind : Fin 4) (rd rs1 : RV.Reg) (nonzero : rd ≠ 0)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction kind rd rs1)) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous kind rd rs1) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (Proth120.Decoded before) (Modular.FrameConstruction.setup_tag _)
    (decoder_mask before kind rd rs1 nonzero fetched)
  refine ⟨rows, ?_⟩
  apply Proth120.Completeness.row (Proth120.Completeness.publicRows_complete _ _ _ _)
  · exact source_holds (parameters before time previous rd rs1) pcFits aligned fits earlier
      .proth120 kind (arguments before rd rs1) (Trace.ROM.wordsRV before)
  · intro _
    exact decoded before time previous kind rd rs1 nonzero fetched

end Airbender.UnifiedReduced.Standard.Construction.Rotate
