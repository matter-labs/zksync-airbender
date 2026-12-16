module
public import Proven.UnifiedReduced.Modular.Completeness
public import Proven.Compiler.UnifiedSourceCompleteness
public import Human.Circuits.UnifiedReduced.Proth120Execution

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.Construction
open AddSub.Modular Arithmetic Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The actual cached BabyBear gates or sparse Proth120 gates, with all logical placements. -/
def NativeGates : (profile : Standard.Profile) →
    (Nat → ZMod profile.modulus) → (GKRAddress → ZMod profile.modulus) → Prop
  | .babyBear, logical, physical =>
      NativeArithmetic.Holds Captures.Unified.imported.circuit physical ∧
        NativeArithmetic.PlacementAgreement Captures.Unified.imported.circuit physical logical
  | .proth120, logical, physical => Proth120.NativeArithmetic physical logical

/-- Arbitrary RV32 operands construct actual native scalar gates in both emitted layouts.
    The logical row also satisfies its full source and clock lookups. -/
theorem native_arithmetic_witness (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (rom : Nat → BitVec 32) :
    ∃ (logical : Nat → ZMod profile.modulus) (physical : GKRAddress → ZMod profile.modulus),
      NativeGates profile logical physical ∧
      FlatOperation.ConstraintsHoldFlat (Verification.environment logical)
        (operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) ∧
      logical 4 = 1 ∧ (wordAt logical 36).toBitVec = a ∧ (wordAt logical 42).toBitVec = b ∧
      (wordAt logical 48).toBitVec = old ∧ (wordAt logical 50).toBitVec = RV.mopVal op.rvOp a b old := by
  obtain ⟨logical, holds, active, mapped⟩ := source_witness profile op a b old rom
  have core := Verification.holds_of_sublist holds (List.sublist_append_left _ _)
  have equations := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).1
  cases profile with
  | babyBear =>
    obtain ⟨physical, native⟩ := NativeExtension.Unified.native_of_equations _ logical equations
    exact ⟨logical, physical, native, holds, active, mapped⟩
  | proth120 =>
    exact ⟨logical, Proth120.Completeness.physical logical,
      Proth120.Completeness.arithmetic _ logical equations, holds, active, mapped⟩

def decoderMask : Opcode → Nat | .add => 8 | .sub => 16 | .mul => 32 | .fma => 64

def decoderQuery {p : Nat} (op : Opcode) : Vector (ZMod p) 9 :=
  #v[0,0,1,2,3,0,0,0,(decoderMask op : ZMod p)]

private theorem proth120_query (op : Opcode) (a b old : BitVec 32) :
    Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns Proth120.importedConstraintsDecoderColumns
      (assignment op a b old) = decoderQuery (p := proth120Modulus) op := by
  cases op <;> kernel_rfl

private theorem proth120_decoded (op : Opcode) (before : RV.State) (pc : before.pc = 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp 3 1 2)) :
    Proth120.Decoded before (decoderQuery op) := by
  refine ⟨.mop op.rvOp 3 1 2, ⟨.machine, 1, 2, 3, ⟨0,0⟩, decoderMask op, 0⟩, fetched, ?_, ?_⟩
  · cases op <;> rfl
  · simp [Trace.RVProgramEntry.query, Word.ofBitVec, limbBase, pc, decoderQuery]

/-- A public modular instruction at PC zero constructs every native Proth120 row gate
    and exact lookup operand, from its RV register values and public table interpretation.
    Global memory/state permutations and trace assembly are separate obligations. -/
theorem proth120_native_row (op : Opcode) (before : RV.State) (pc : before.pc = 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp 3 1 2))
    (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before)) (Proth120.Decoded before))
    (complete : Proth120.Completeness.PublicRowsComplete rows) :
    let logical := assignment (p := proth120Modulus) op (before.getReg 1) (before.getReg 2) (before.getReg 3)
    ∃ physical, Proth120.NativeArithmetic physical logical ∧ Proth120.NativeLookupsMatched rows.generic physical := by
  apply Proth120.Completeness.row complete
  · exact source_holds .proth120 op _ _ _ (Trace.ROM.wordsRV before)
  · intro _
    rw [proth120_query]
    exact proth120_decoded op before pc fetched

end Airbender.UnifiedReduced.Modular.Construction
