module
public import Proven.UnifiedReduced.Modular.RowConstruction
public import Proven.UnifiedReduced.Modular.Proth120Construction
public import Proven.UnifiedReduced.Modular.LookupConstruction
public import Proven.Compiler.Proth120RowCompleteness
public import Proven.Arithmetic.Word

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.Construction
open AddSub.Modular Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Use each imported layout's full source operations, including its own quotient ranges. -/
def operations : (profile : Standard.Profile) → (Nat → BitVec 32) →
    List (FlatOperation (ZMod profile.modulus))
  | .babyBear, words => UnifiedReduced.importedConstraints (Setup.tableWith words)
  | .proth120, words => Proth120.importedConstraints (Proth120.tableWith words)

theorem source_holds (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (words : Nat → BitVec 32) :
    FlatOperation.ConstraintsHoldFlat (Verification.environment (assignment op a b old))
      (operations profile words ++ UnifiedReduced.importedConstraintsTimestampLookups) := by
  apply Verification.holds_append
  · apply FlatOperation.constraintsHoldFlat_iff_forall_mem.mpr
    cases profile with
    | babyBear => exact ⟨babyBear_equations op a b old _, babyBear_lookups op a b old words⟩
    | proth120 => exact ⟨proth120_equations op a b old _, proth120_lookups op a b old words⟩
  · exact clocks op a b old profile.modulus (by cases profile <;> simp [Standard.Profile.modulus])

private def encodedWord {p : Nat} (n : Nat) : Word :=
  ⟨((n % 65536 : Nat) : ZMod p).val, ((n / 65536 : Nat) : ZMod p).val⟩

private theorem encoded_word {p : Nat} [CircuitField p] (n : Nat) (bound : n < 4294967296) :
    (encodedWord (p := p) n).toBitVec = BitVec.ofNat 32 n := by
  have capacity : 65536 < p := lt_trans (by decide : 65536 < 2^30) CircuitField.limbCapacity
  have lo : n % 65536 < p := lt_trans (Nat.mod_lt n (by decide)) capacity
  have hi : n / 65536 < p := lt_trans
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)).mpr bound) capacity
  simp only [encodedWord, Word.toBitVec, Word.value, limbBase,
    ZMod.val_natCast_of_lt lo, ZMod.val_natCast_of_lt hi]
  exact congrArg (BitVec.ofNat 32) (Nat.mod_add_div n 65536)

/-- The constructed circuit row keeps all original operands and writes the specified guest result. -/
theorem words {p : Nat} [CircuitField p] (op : Opcode) (a b old : BitVec 32) :
    (wordAt (assignment (p := p) op a b old) 36).toBitVec = a ∧
    (wordAt (assignment (p := p) op a b old) 42).toBitVec = b ∧
    (wordAt (assignment (p := p) op a b old) 48).toBitVec = old ∧
    (wordAt (assignment (p := p) op a b old) 50).toBitVec = RV.mopVal op.rvOp a b old := by
  have first : wordAt (assignment (p := p) op a b old) 36 = encodedWord (p := p) a.toNat := by cases op <;> rfl
  have second : wordAt (assignment (p := p) op a b old) 42 = encodedWord (p := p) b.toNat := by cases op <;> rfl
  have previous : wordAt (assignment (p := p) op a b old) 48 = encodedWord (p := p) old.toNat := by cases op <;> rfl
  have result : wordAt (assignment (p := p) op a b old) 50 = encodedWord (p := p) (output op a b old) := by cases op <;> rfl
  rw [first, second, previous, result, encoded_word _ a.isLt, encoded_word _ b.isLt,
    encoded_word _ old.isLt, encoded_word _ (lt_trans (output_bound op a b old) (by decide)), output_rv]
  simp

/-- All four guest BabyBear operations admit a complete structured row in both host layouts,
    for arbitrary RV32 operands and public ROM contents. Decoder membership and global trace
    assembly remain separate obligations. No circuit-acceptance premise is assumed. -/
theorem source_witness (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (rom : Nat → BitVec 32) :
    ∃ w : Nat → ZMod profile.modulus,
      FlatOperation.ConstraintsHoldFlat (Verification.environment w)
        (operations profile rom ++ UnifiedReduced.importedConstraintsTimestampLookups) ∧
      w 4 = 1 ∧ (wordAt w 36).toBitVec = a ∧ (wordAt w 42).toBitVec = b ∧
      (wordAt w 48).toBitVec = old ∧ (wordAt w 50).toBitVec = RV.mopVal op.rvOp a b old := by
  refine ⟨assignment op a b old, source_holds profile op a b old rom, ?_, words op a b old⟩
  cases op <;> rfl

end Airbender.UnifiedReduced.Modular.Construction
