module
public import Proven.UnifiedReduced.Standard.CompletenessLimits
public import Proven.UnifiedReduced.Standard.Execution
public import Proven.UnifiedReduced.Proth120.Padding

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Completeness
open Arithmetic Trace PaddingBoundary
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

def multiplyAfter : RV.State := (multiplyInitial.setReg 1 0).nextInstr

theorem multiply_result (profile : Profile) :
    RV.runAt (profile.romLimbs * 65536) 1 multiplyInitial = some multiplyAfter := by
  cases profile <;> kernel_rfl

private theorem multiply_fetch (pc : RV.Word) (aligned : pc.toNat % 4 = 0)
    (inside : pc.toNat + 4 ≤ Proth120.romEnd) :
    RV.read multiplyInitial.rom pc 4 = if pc = 0 then 0x020000b3 else 0 := by
  by_cases zero : pc = 0
  · subst pc
    kernel_rfl
  · simp only [ite_eq_right zero]
    change pc.toNat + 4 ≤ 524288 at inside
    have positive : pc.toNat ≠ 0 := by
      intro h
      apply zero
      exact BitVec.eq_of_toNat_eq (by simpa using h)
    have lower : 4 ≤ pc.toNat := by omega
    have byte (i : Nat) (bound : i ≤ 3) : multiplyInitial.rom (pc + BitVec.ofNat 32 i) = 0 := by
      have value : (pc + BitVec.ofNat 32 i).toNat = pc.toNat + i := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have nonzero : pc + BitVec.ofNat 32 i ≠ 0 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [value] at this
        change pc.toNat + i = 0 at this
        omega
      have notThree : pc + BitVec.ofNat 32 i ≠ 3 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [value] at this
        change pc.toNat + i = 3 at this
        omega
      simp only [multiplyInitial, ite_eq_right nonzero, ite_eq_right notThree]
    have b0 : multiplyInitial.rom pc = 0 := by simpa using byte 0 (by decide)
    have b1 : multiplyInitial.rom (pc + 1) = 0 := byte 1 (by decide)
    have b2 : multiplyInitial.rom (pc + 2) = 0 := byte 2 (by decide)
    have b3 : multiplyInitial.rom (pc + 3) = 0 := byte 3 (by decide)
    simp only [RV.read, BitVec.add_assoc]
    have two : (1 + 1 : RV.Word) = 2 := by kernel_rfl
    have three : (1 + 2 : RV.Word) = 3 := by kernel_rfl
    rw [two, three, b0, b1, b2, b3]
    decide

private theorem literal_multiply : RV.decode (0x020000b3 : RV.Word) = some (.op .mul 1 0 0) := by
  kernel_rfl

private theorem literal_zero : RV.decode (0 : RV.Word) = none := by kernel_rfl

private theorem multiply_no_public_decode (pc : RV.Word) (aligned : pc.toNat % 4 = 0)
    (inside : pc.toNat + 4 ≤ Proth120.romEnd) (read : Bool) (query : Vector (ZMod proth120Modulus) 9) :
    ¬ Proth120.PublicDecode {multiplyInitial with pc} read query := by
  rintro (⟨_, decoded⟩ | csr)
  · obtain ⟨instruction, data, decoded, fields, _⟩ := decoded
    change RV.decode (RV.read multiplyInitial.rom pc 4) = some instruction at decoded
    rw [multiply_fetch pc aligned inside] at decoded
    split_ifs at decoded
    · rw [literal_multiply] at decoded
      obtain rfl := Option.some.inj decoded
      rw [multiply_not_proth120] at fields
      cases fields
    · rw [literal_zero] at decoded
      cases decoded
  · obtain ⟨register, _, decoded, _⟩ := csr
    change RV.decode (RV.read multiplyInitial.rom pc 4) =
      some (if read then .inputRead register else .inputWrite register) at decoded
    rw [multiply_fetch pc aligned inside] at decoded
    split_ifs at decoded
    all_goals simp only [literal_multiply, literal_zero] at decoded
    all_goals cases read <;> cases decoded

/-- Any accepted native submission for this program has no participating CPU row. -/
theorem multiply_native_rows_empty {trace : Proth120.WrapTrace} {cells : List Cell}
    (h : Proth120.PaddedInputs trace multiplyInitial cells) : (active trace).rows = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row member
  obtain ⟨aligned, inside, selected, rows, physical, arithmetic, matched⟩ := h.project.rows row member
  have decoded := (Proth120.native_row _ _ rows physical _ arithmetic matched).2 selected
  exact multiply_no_public_decode _ aligned inside _ _ decoded

/-- A legal one-step RV run has no native Proth120 trace realizing that run, even with
    arbitrary disabled padding. The unrestricted execution-completeness implication is false. -/
theorem multiply_no_native_trace :
    ¬ ∃ (trace : Proth120.WrapTrace) (cells : List Cell) (consumed : Nat),
      Proth120.PaddedInputs trace multiplyInitial cells ∧
        RealizesRun trace multiplyInitial cells consumed (RV.runAt Proth120.romEnd 1 multiplyInitial) := by
  rintro ⟨trace, cells, consumed, h, realizes⟩
  have empty := multiply_native_rows_empty h
  have native := Proth120.padded_trace_soundness trace multiplyInitial cells h
  change RealizesRun (active trace) multiplyInitial cells _
    (RV.runAt Proth120.romEnd (active trace).rows.length multiplyInitial) at native
  rw [empty, List.length_nil, RV.runAt] at native
  obtain ⟨after, result, _, terminal, _⟩ := native
  obtain rfl := Option.some.inj result
  change RealizesRun trace multiplyInitial cells consumed
    (RV.runAt (Profile.proth120.romLimbs * 65536) 1 multiplyInitial) at realizes
  rw [multiply_result] at realizes
  obtain ⟨after, result, _, finish, _⟩ := realizes
  obtain rfl := Option.some.inj result
  have impossible : (0 : RV.Word) = 4 := terminal.trans finish.symm
  exact (by decide : ¬ (0 : RV.Word) = 4) impossible

end Airbender.UnifiedReduced.Standard.Completeness
