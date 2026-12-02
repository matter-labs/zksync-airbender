module
public import Proven.UnifiedReduced.Standard.Construction.Nop.Completeness
public import Proven.UnifiedReduced.Modular.FrameConstruction.PublicRows

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Nop
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) :
    Modular.FrameConstruction.Parameters :=
  Modular.FrameConstruction.parameters before time previous 0 0 0

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) : Nat → ZMod proth120Modulus :=
  (parameters before time previous).frame.apply assignment

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (instruction : RV.Instr)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (fields : Proth120.decoderFields instruction = some rvNopFields) :
    Proth120.Decoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous)) := by
  exact ⟨instruction, rvNopFields, fetched, fields, by kernel_rfl⟩

theorem decoder_mask (before : RV.State) (instruction : RV.Instr)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (fields : Proth120.decoderFields instruction = some rvNopFields)
    (v : Vector (ZMod proth120Modulus) 9) (member : Proth120.Decoded before v) : v[8] ≠ 0 := by
  obtain ⟨other, data, fetch, metadata, query⟩ := member
  rw [fetched] at fetch
  obtain rfl := Option.some.inj fetch
  rw [fields] at metadata
  obtain rfl := Option.some.inj metadata
  rw [query]
  change (1 : ZMod proth120Modulus) ≠ 0
  decide +kernel

/-- The native x0 preprocessing row constructs its public relation, scalar gates,
    and every native lookup. Aliased register0 ports retain separate predecessor times. -/
theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (instruction : RV.Instr) (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction)
    (fields : Proth120.decoderFields instruction = some rvNopFields) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (Proth120.Decoded before) (Modular.FrameConstruction.setup_tag _)
    (decoder_mask before instruction fetched fields)
  refine ⟨rows, ?_⟩
  apply Proth120.Completeness.row (Proth120.Completeness.publicRows_complete _ _ _ _)
  · exact source_holds (parameters before time previous) pcFits aligned fits earlier .proth120
      (Trace.ROM.wordsRV before)
  · intro _
    exact decoded before time previous instruction fetched fields

end Airbender.UnifiedReduced.Standard.Construction.Nop
