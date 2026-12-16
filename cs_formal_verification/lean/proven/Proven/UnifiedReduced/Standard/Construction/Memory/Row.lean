module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Completeness
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def instruction (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : RV.Instr :=
  if store then .store 4 rs2 rs1 offset else .load 4 true rd rs1 offset

def fields (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32) : Trace.DecoderData Trace.UnifiedFamily :=
  ⟨.machine, rs1, (if store then rs2 else 0), (if store then 0 else rd),
    Airbender.Arithmetic.Word.ofBitVec offset, (if store then 262144 else 131072), 0⟩

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) : Modular.FrameConstruction.Parameters :=
  Modular.FrameConstruction.parameters before time previous (if store then 0 else rd) rs1 (if store then rs2 else 0)

def arguments (before : RV.State) (store : Bool) (rd rs1 rs2 : RV.Reg) (offset memoryWord : BitVec 32) : Arguments :=
  ⟨before.getReg rs1, (if store then before.getReg rs2 else memoryWord),
    (if store then memoryWord else before.getReg rd), offset⟩

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) (offset memoryWord : BitVec 32) : Nat → ZMod proth120Modulus :=
  assignment .proth120 store (Trace.ROM.wordsRV before) (parameters before time previous store rd rs1 rs2)
    (arguments before store rd rs1 rs2 offset memoryWord)

theorem decoder_fields (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : store = false → rd ≠ 0) :
    Proth120.decoderFields (instruction store rd rs1 rs2 offset) = some (fields store rd rs1 rs2 offset) := by
  cases store
  · have nz := nonzero rfl
    simp only [instruction, Proth120.decoderFields, rvDecoderFields, rvNopWrite, rvWordFields,
      nz, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rfl

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) (offset memoryWord : BitVec 32)
    (nonzero : store = false → rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction store rd rs1 rs2 offset)) :
    Proth120.Decoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous store rd rs1 rs2 offset memoryWord)) := by
  refine ⟨_, fields store rd rs1 rs2 offset, fetched, decoder_fields store rd rs1 rs2 offset nonzero, ?_⟩
  cases store <;> kernel_rfl

theorem decoder_mask (before : RV.State) (store : Bool) (rd rs1 rs2 : RV.Reg) (offset : BitVec 32)
    (nonzero : store = false → rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction store rd rs1 rs2 offset))
    (v : Vector (ZMod proth120Modulus) 9) (member : Proth120.Decoded before v) : v[8] ≠ 0 := by
  obtain ⟨instr, data, fetch, metadata, query⟩ := member
  rw [fetched] at fetch
  obtain rfl := Option.some.inj fetch
  rw [decoder_fields store rd rs1 rs2 offset nonzero] at metadata
  obtain rfl := Option.some.inj metadata
  rw [query]
  cases store
  · change (131072 : ZMod proth120Modulus) ≠ 0
    decide +kernel
  · change (262144 : ZMod proth120Modulus) ≠ 0
    decide +kernel

theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (store : Bool) (rd rs1 rs2 : RV.Reg) (offset memoryWord : BitVec 32)
    (nonzero : store = false → rd ≠ 0) (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction store rd rs1 rs2 offset))
    (wordAligned : address (arguments before store rd rs1 rs2 offset memoryWord) % 4 = 0)
    (writable : store = true → 8 * 65536 ≤ address (arguments before store rd rs1 rs2 offset memoryWord)) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous store rd rs1 rs2 offset memoryWord) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (Proth120.Decoded before) (Modular.FrameConstruction.setup_tag _)
    (decoder_mask before store rd rs1 rs2 offset nonzero fetched)
  refine ⟨rows, ?_⟩
  apply Proth120.Completeness.row (Proth120.Completeness.publicRows_complete _ _ _ _)
  · exact source_holds (parameters before time previous store rd rs1 rs2) pcFits aligned fits earlier
      .proth120 store (arguments before store rd rs1 rs2 offset memoryWord) (Trace.ROM.wordsRV before) wordAligned writable
  · intro _
    exact decoded before time previous store rd rs1 rs2 offset memoryWord nonzero fetched

end Airbender.UnifiedReduced.Standard.Construction.Memory
