module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Row
public import Proven.UnifiedReduced.RV.Setup

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

private theorem natural_tag (words : Nat → BitVec 32) (i : Fin 2097537) :
    (Setup.rowWith words i)[9] ≠ 46 := by
  have bound := i.isLt
  unfold Setup.rowWith
  split
  · unfold Setup.fixedRow
    dsimp only
    split
    · rename_i h
      simp only [Setup.binaryRow, Vector.getElem_set_self]
      have small := Setup.Proofs.RV.shift_tag_bound (⟨i.val, h⟩ : Fin 524545)
      unfold Setup.binaryTag
      split_ifs <;> omega
    · split
      · change (1 : Nat) ≠ 46
        decide
      · split
        · change (5 : Nat) ≠ 46
          decide
        · split
          · change (2 : Nat) ≠ 46
            decide
          · split
            · change (51 : Nat) ≠ 46
              decide
            · change 47 + (i.val - 786817) / 65536 ≠ 46
              omega
  · norm_num

theorem setup_tag (words : Nat → BitVec 32) (v : Vector (ZMod proth120Modulus) 10)
    (member : (Proth120.tableWith words).Contains #[] v) : v[9] ≠ 46 := by
  obtain ⟨i, rfl⟩ := member
  let j : Fin 2097537 := ⟨i.val, lt_of_lt_of_le i.isLt (by decide)⟩
  have different := natural_tag words j
  have bound : (Setup.rowWith words j)[9] < proth120Modulus :=
    lt_trans (Setup.Proofs.RV.row_tag_bound words j) (by decide)
  change ((Setup.rowWith words j).map (fun n : Nat => (n : ZMod proth120Modulus)))[9] ≠ 46
  simp only [Vector.getElem_map]
  intro equal
  have equality := congrArg ZMod.val equal
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt bound,
    show (46 : ZMod proth120Modulus).val = 46 from by kernel_rfl] at equality
  exact different equality

theorem decoder_mask (before : RV.State) (op : Opcode) (rd rs1 rs2 : RV.Reg)
    (nonzero : rd ≠ 0)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp rd rs1 rs2))
    (v : Vector (ZMod proth120Modulus) 9) (member : Proth120.Decoded before v) : v[8] ≠ 0 := by
  obtain ⟨instruction, data, fetch, fields, query⟩ := member
  rw [fetched] at fetch
  obtain rfl := Option.some.inj fetch
  have known : Proth120.decoderFields (.mop op.rvOp rd rs1 rs2) =
      some ⟨.machine, rs1, rs2, rd, ⟨0,0⟩, Construction.decoderMask op, 0⟩ := by
    cases op <;> simp only [Proth120.decoderFields, rvDecoderFields, Opcode.rvOp,
      rvNopWrite, nonzero, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
  rw [known] at fields
  obtain rfl := Option.some.inj fields
  rw [query]
  change (Construction.decoderMask op : ZMod proth120Modulus) ≠ 0
  cases op <;> decide +kernel

/-- Construct the public relation as well as every native scalar and lookup witness.
    Only architectural decode and numerical capacity/history premises remain. -/
theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (op : Opcode) (rd rs1 rs2 : RV.Reg) (nonzero : rd ≠ 0)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288)
    (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (.mop op.rvOp rd rs1 rs2)) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (Proth120.Decoded before)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous op rd rs1 rs2) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (Proth120.Decoded before) (setup_tag _) (decoder_mask before op rd rs1 rs2 nonzero fetched)
  refine ⟨rows, ?_⟩
  exact native_row before time previous op rd rs1 rs2 nonzero pcFits aligned fits earlier fetched rows
    (Proth120.Completeness.publicRows_complete _ _ _ _)

end Airbender.UnifiedReduced.Modular.FrameConstruction
