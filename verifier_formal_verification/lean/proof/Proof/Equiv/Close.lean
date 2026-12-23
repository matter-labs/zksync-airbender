import Proof.Equiv.Walk
import Proof.Equiv.IntervalCases

/-! Closing a decoder row after `walk_decoder`: Sail's decoded instruction (fields as bit slices of the word)
equals `toSail` of our decoded instruction (fields as decoded values), field by field, bit by bit. -/

open Sail SailRV32 SailRV32.Functions

open Lean Meta Elab Tactic in
/-- Put the known bits (`Bits` hypotheses) into the goal: every fully known slice becomes a literal. -/
elab "subst_known" : tactic => withMainContext do
  let facts ← Proof.Equiv.getFacts
  let g ← getMainGoal
  let (e, pf) ← Proof.Equiv.substKnown facts (← g.getType)
  let some pf := pf | return
  replaceMainGoal [← g.replaceTargetEq e pf]

open Lean Meta Elab Tactic in
/-- Each `Bits` hypothesis, also as single-bit facts `w.getLsbD i = …`. -/
elab "bits_lsb" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``Proof.Equiv.Bits 4 then
      let pf ← mkAppM ``Proof.Equiv.getLsbD_of_bits #[d.toExpr]
      let (_, g') ← (← g.assert (← mkFreshUserName `hbit) (← inferType pf) pf).intro1P
      g := g'
  replaceMainGoal [g]

/-- One field: Sail's bit slices = our decoded value, compared bit by bit. -/
macro "close_field" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  try simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, Functions.regidx_bit_width] at hj ⊢
  try simp only [Nat.reduceAdd, Nat.reduceSub] at hj
  have hj32 : j < 32 := by omega
  first
    | (simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
        BitVec.getElem_signExtend, BitVec.getElem_append, BitVec.getLsbD_setWidth, BitVec.getElem_setWidth, hj, hj32]
       done)
    | (simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, BitVec.getElem_signExtend,
         BitVec.getLsbD_setWidth, BitVec.getElem_setWidth, hj, hj32]
       rw [BitVec.getLsbD_append]
       simp [BitVec.getLsbD_extractLsb', hj, hj32]
       all_goals omega)
    | (interval_cases j <;> (simp_all [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend,
         BitVec.getElem_signExtend, BitVec.getLsbD_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_append,
         BitVec.getElem_append]; done))))

/-- After `walk_decoder`: the goal `runSail (pure x) σ = .ok (toSail i) σ`, closed field by field. -/
macro "close_row" : tactic => `(tactic| (
  rw [Proof.runF_pure]
  subst_known
  bits_lsb
  simp only [Airbender.toSail, Airbender.sailBranchOp, Airbender.sailAluOp, EStateM.Result.ok.injEq,
    instruction.Make_instruction_B.injEq, instruction.Make_instruction_C.injEq, instruction.Make_instruction_D.injEq,
    instruction.Make_instruction_I.injEq, instruction.Make_instruction_J.injEq, instruction.Make_instruction_L.injEq,
    instruction.Make_instruction_M.injEq, instruction.Make_instruction_R.injEq, instruction.Make_instruction_S.injEq,
    instruction.Make_instruction_U.injEq, instruction.Make_instruction_Z.injEq,
    instruction_U.UTYPE.injEq, instruction_J.JAL.injEq, instruction_J.JALR.injEq, instruction_B.BTYPE.injEq,
    instruction_I.ITYPE.injEq, instruction_S.SHIFTIOP.injEq, instruction_R.RTYPE.injEq, instruction_L.LOAD.injEq,
    instruction_S.STORE.injEq, instruction_M.MUL.injEq, instruction_D.DIV.injEq, instruction_R.REM.injEq,
    instruction_Z.ZIMOP_MOP_RR.injEq, instruction_Z.ZIMOP_MOP_R.injEq, instruction_R.REV8.injEq,
    instruction_C.CSRReg.injEq, Airbender.csrToSail, RV.DelegationKind.csr,
    Airbender.mopIndex,
    Prod.mk.injEq, and_true, true_and]
  and_intros
  all_goals first | rfl | decide | (congr 1; close_field) | close_field))
