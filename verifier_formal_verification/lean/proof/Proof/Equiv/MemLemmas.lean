import Proof.Equiv.Run
import Proof.Sail.KernelRfl
import Proof.RV.Geometry

/-! Address facts for Sail's memory path on Airbender (machine mode, no pointer masking, no paging). -/

open Sail SailRV32 SailRV32.Functions Machine

namespace Proof.Equiv

variable {g : RV.RomGeometry}

@[sail_norm] theorem pm_transform_PA_zero (a : BitVec 32) : pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := by
  simp only [pm_transform_PA, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Functions.xlen]
  congr 1; apply BitVec.eq_of_toNat_eq; simp

@[sail_norm] theorem bits_of_virtaddr_mk (a : BitVec 32) : bits_of_virtaddr (.Virtaddr a) = a := rfl

set_option maxRecDepth 1000000 in
@[sail_norm] theorem stInit_cur_privilege : (Airbender.resetState g).regs .cur_privilege = .Machine := by
  rw [Proof.resetState_regs (by decide)]; kernel_rfl

/-- No debug trigger is set up (Sail's reset leaves them all `T_disabled`): the memory-trigger checks match nothing. -/
@[sail_norm] theorem stInit_triggers : (Airbender.resetState g).regs .triggers = default := by
  rw [Proof.resetState_regs (by decide)]; kernel_rfl

attribute [sail_norm] Int.toNat_zero ite_self Int.toNat_natCast bne_self_eq_false Bool.false_and Bool.and_false
  Bool.false_eq_true ite_false ite_true Bool.true_and Bool.and_true

@[sail_norm] theorem int_toNat_ofNat (n : Nat) : (OfNat.ofNat n : Int).toNat = OfNat.ofNat n := rfl

@[sail_norm] theorem addInt_zero {n : Nat} (a : BitVec n) : BitVec.addInt a 0 = a := by
  simp only [BitVec.addInt]; rw [show (BitVec.ofInt n 0) = 0#n from by simp, BitVec.add_zero]

theorem is_aligned_vaddr_iff (a : BitVec 32) (n : Nat) :
    is_aligned_vaddr (.Virtaddr a) n = decide (a.toNat % n = 0) := by
  simp only [is_aligned_vaddr, BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  rw [← Int.natCast_emod]; by_cases h : a.toNat % n = 0 <;> simp [h]; exact_mod_cast fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem is_aligned_paddr_iff (a : BitVec 32) (n : Nat) :
    is_aligned_paddr (.Physaddr (zero_extend (m := 34) a)) n = decide (a.toNat % n = 0) := by
  simp only [is_aligned_paddr, BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  have : (BitVec.zeroExtend 34 a).toNat = a.toNat := by simp; omega
  rw [this]
  rw [← Int.natCast_emod]; by_cases h : a.toNat % n = 0 <;> simp [h]; exact_mod_cast fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem is_aligned_paddr_iff' (x : physaddrbits) (n : Nat) :
    is_aligned_paddr (.Physaddr x) n = decide (x.toNat % n = 0) := by
  simp only [is_aligned_paddr, BitVec.toNatInt]
  rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  rw [← Int.natCast_emod]; by_cases h : x.toNat % n = 0 <;> simp [h]; exact_mod_cast fun hd => h (Nat.mod_eq_zero_of_dvd hd)

theorem zero_extend_toNat (a : BitVec 32) {m : Nat} (h : 32 ≤ m) : (zero_extend (m := m) a).toNat = a.toNat := by
  simp only [zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth]
  have := a.isLt
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h))

theorem pma_regions_eq {σ : SailState} (hs : Airbender.Configured g σ) : σ.regs .pma_regions = Airbender.memoryMap g := by
  rw [hs .pma_regions rfl]; rfl

/-- The memory map's RAM region, for either ROM geometry (each case evaluated on its own map). -/
theorem match_ram (a : BitVec 32) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8) (h1 : Airbender.RAM_START g ≤ a.toNat)
    (h2 : a.toNat + w ≤ Airbender.RAM_END) :
    matching_pma_region (Airbender.memoryMap g) (.Physaddr (zero_extend (m := 34) a)) w =
      some (Airbender.region (Airbender.RAM_START g) (Airbender.RAM_END - Airbender.RAM_START g) true true false) := by
  cases g
  all_goals
    simp only [Airbender.RAM_START, Airbender.RAM_END, RV.ROM_END, RV.RAM_END] at h1 h2
    simp only [matching_pma_region, matching_pma_region_bits_range, Airbender.memoryMap, Airbender.region,
      range_subset, zopz0zIzJ_u, BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend, bits_of_physaddr, to_bits,
      Airbender.RAM_START, Airbender.RAM_END, RV.ROM_END, RV.RAM_END]
    have hw' : (get_slice_int 64 (↑w) 0 : BitVec 64).toNat = w := by
      simp [get_slice_int]; omega
    have ha32 := a.isLt
    have e1 : (BitVec.zeroExtend 64 (BitVec.zeroExtend 34 a)).toNat = a.toNat := by simp; omega
    simp [BitVec.toNat_sub, BitVec.toNat_add, hw']
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The memory map's ROM region, for either ROM geometry. -/
theorem match_rom (a : BitVec 32) (w : Nat) (hw0 : 0 < w) (hw : w ≤ 8) (h2 : a.toNat + w ≤ Airbender.RAM_START g) :
    matching_pma_region (Airbender.memoryMap g) (.Physaddr (zero_extend (m := 34) a)) w =
      some (Airbender.region 0 (Airbender.RAM_START g) true false true) := by
  cases g
  all_goals
    simp only [Airbender.RAM_START, RV.ROM_END] at h2
    simp only [matching_pma_region, matching_pma_region_bits_range, Airbender.memoryMap, Airbender.region,
      range_subset, zopz0zIzJ_u, BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend, bits_of_physaddr, to_bits,
      Airbender.RAM_START, Airbender.RAM_END, RV.ROM_END, RV.RAM_END]
    have hw' : (get_slice_int 64 (↑w) 0 : BitVec 64).toNat = w := by
      simp [get_slice_int]; omega
    have ha32 := a.isLt
    have e1 : (BitVec.zeroExtend 64 (BitVec.zeroExtend 34 a)).toNat = a.toNat := by simp; omega
    simp [BitVec.toNat_sub, BitVec.toNat_add, hw']
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem page_mask_eq :
    (BitVec.updateSubrange ones ((fun x y => x - y) (↑Functions.pagesize_bits : Int) 1).toNat 0 zeros : BitVec 32) =
      0xFFFFF000#32 := by decide

/-- An aligned access of 1, 2 or 4 bytes never crosses a 4 KiB page. -/
theorem same_page (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (ha : a.toNat % w = 0) :
    (a &&& 0xFFFFF000#32 == a + BitVec.ofNat 32 w - 1#32 &&& 0xFFFFF000#32) = true := by
  rw [beq_iff_eq]
  have hlt := a.isLt
  have hsum : (a + BitVec.ofNat 32 w - 1#32).toNat = a.toNat + w - 1 := by
    rcases hw with rfl | rfl | rfl <;> simp [BitVec.toNat_add, BitVec.toNat_sub] <;> omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases hi12 : i < 12
  · have : (0xFFFFF000#32 : BitVec 32).getLsbD i = false := by interval_cases i <;> rfl
    simp [this]
  · congr 1
    simp only [BitVec.getLsbD, hsum, Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    interval_cases i <;> rcases hw with rfl | rfl | rfl <;> simp <;> omega

end Proof.Equiv

open Lean Meta Elab Tactic in
/-- Replace each closed bit-vector subterm of the goal (e.g. a mask built from `ones`, `zeros`, shifts) by its value,
each step checked by the kernel. -/
elab "eval_bv" : tactic => withMainContext do
  let g ← getMainGoal
  let ref ← IO.mkRef (#[] : Array Expr)
  forEachExpr (← instantiateMVars (← g.getType)) fun x => do
    unless x.hasMVar || x.hasLooseBVars do
      let ty ← try inferType x catch _ => return
      if ty.isAppOfArity ``BitVec 1 && (← getBitVecValue? x).isNone && !x.isAppOf ``OfNat.ofNat then
        ref.modify (·.push x)
  let mut g := g
  let cands := (← ref.get).qsort (fun a b => a.approxDepth.toNat > b.approxDepth.toNat)
  for x in cands do
    -- widths written as `length y` mention `y`; they are just numbers
    let xc ← Meta.transform x (post := fun e => do
      if e.isAppOfArity ``Sail.BitVec.length 2 then
        if let some n ← (evalNat (e.getArg! 0)).run then return .done (mkNatLit n)
      return .continue)
    if xc.hasFVar then continue
    unless ((← instantiateMVars (← g.getType)).find? (· == x)).isSome do
      continue
    let ty ← inferType x
    let some w ← (evalNat (ty.appArg!)).run | continue
    let v ← try unsafe evalExpr (BitVec w) (mkApp (mkConst ``BitVec) (mkNatLit w)) xc
      catch e => do trace[debug] "eval_bv: eval failed {x}: {e.toMessageData}"; continue
    let lit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit v.toNat)
    -- the kernel checks the closed `xc` (its fast `Nat` arithmetic is off on terms with free variables)
    let pf ← try mkExpectedTypeHint (← mkAuxTheoremNow (← mkEq xc lit) (← mkEqRefl xc)) (← mkEq x lit)
      catch e => do trace[debug] "eval_bv: kernel check failed {x}: {e.toMessageData}"; continue
    let r ← try g.rewrite (← g.getType) pf
      catch e => do trace[debug] "eval_bv: rewrite failed {x}: {e.toMessageData}"; continue
    g ← g.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- Replace every closed `Nat`/`Int`/`Bool` subterm of the goal (inside types too) by its value, e.g. a width
`8 * (if c then 4 else 4)` by `32`, or `CannotSplit == CannotSplit` by `true`: a definitional change, checked by the
kernel on closed terms (never on ones mentioning the reset state, which the kernel would re-run). -/
elab "eval_closed" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let ty' ← Meta.transform ty (pre := fun e => do
    if e.hasFVar || e.hasMVar || e.hasLooseBVars || e.isRawNatLit || e.nat?.isSome || e.int?.isSome ||
        e.isConstOf ``Bool.true || e.isConstOf ``Bool.false || e.containsConst (· == ``Airbender.resetState) then
      return .continue
    let t ← whnfR (← inferType e)
    if t.isConstOf ``Nat then
      if let some n ← (try some <$> (unsafe evalExpr Nat t e) catch _ => pure none) then return .done (toExpr n)
    if t.isConstOf ``Int then
      if let some n ← (try some <$> (unsafe evalExpr Int t e) catch _ => pure none) then return .done (toExpr n)
    if t.isConstOf ``Bool then
      if let some b ← (try some <$> (unsafe evalExpr Bool t e) catch _ => pure none) then return .done (toExpr b)
    return .continue)
  replaceMainGoal [← g.replaceTargetDefEq ty']

/-- Side conditions on the memory path (alignment, page split), from the hypotheses in context. -/
macro "mem_side" : tactic => `(tactic| first
  | (eval_closed; simp only [Bool.true_or, Bool.or_true, Bool.false_and, Bool.and_false]; done)
  | (simp only [Int.toNat_zero, Proof.Equiv.pm_transform_PA_zero, Proof.Equiv.is_aligned_vaddr_iff, decide_true,
      decide_false, *] <;> first | decide | with_reducible rfl)
  | (simp (disch := decide) only [Proof.Equiv.is_aligned_paddr_iff', Proof.Equiv.zero_extend_toNat, decide_true,
      Bool.true_or, *] <;> first | decide | with_reducible rfl)
  | (simp only [Int.toNat_zero, Proof.Equiv.pm_transform_PA_zero, bits_of_virtaddr, BitVec.addInt, BitVec.subInt,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', ones, zeros, Functions.pagesize_bits, Sail.BitVec.length,
      sail_ones]
     eval_bv
     try simp only [BitVec.shiftLeft_zero, BitVec.reduceNot, BitVec.reduceAnd, BitVec.reduceOr]
     first
      | exact Proof.Equiv.same_page _ 4 (by decide) ‹_›
      | exact Proof.Equiv.same_page _ 2 (by decide) ‹_›
      | exact Proof.Equiv.same_page _ 1 (by decide) ‹_›)
  | (eval_closed
     simp only [Int.toNat_zero, Proof.Equiv.pm_transform_PA_zero, Proof.Equiv.is_aligned_vaddr_iff, decide_true,
       decide_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true,
       Bool.false_or, Bool.or_false, *] <;> first | decide | with_reducible rfl)
  | (simp [SailRV32.not, *]; done))
