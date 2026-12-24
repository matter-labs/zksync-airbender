module
public import Proven.Compiler.WorkerCompleteness.SplitReads

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.SplitViews
open Arithmetic Trace Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

theorem expected_input {kind : Kind} (x : Split.Operands kind) (j : Nat) :
    SplitReads.expected (SplitInputs.input x) j = x.read j := by
  by_cases zero : j = 0
  · subst j; rfl
  · exact ite_eq_right zero

theorem coordinates (lane : Nat) (high : Bool) :
    let j := 2+2*lane+(if high then 1 else 0)
    j ≠ 0 ∧ j ≠ 1 ∧ (j-2)/2 = lane ∧ decide (j%2 = 1) = high := by
  let j := 2+2*lane+(if high then 1 else 0)
  have nonzero : j ≠ 0 := by cases high <;> simp [j]
  have notone : j ≠ 1 := by cases high <;> simp [j]; omega
  have laneIndex : (j-2)/2 = lane := by cases high <;> simp [j]; omega
  have halfIndex : decide (j%2 = 1) = high := by
    cases high
    · have even : j%2 = 0 := by simp [j]
      simp [even]
    · have odd : j%2 = 1 := by simp [j]; omega
      simp [odd]
  exact ⟨nonzero,notone,laneIndex,halfIndex⟩

theorem read_half {kind : Kind} (x : Split.Operands kind) (lane : Fin 7) (high : Bool) :
    x.read (2+2*lane.val+(if high then 1 else 0)) = Word.ofBitVec (Call.half x.lanes[lane] high) := by
  let j := 2+2*lane.val+(if high then 1 else 0)
  obtain ⟨nonzero,notone,laneIndex,halfIndex⟩ := coordinates lane.val high
  change (if j = 0 then _ else if j = 1 then _ else _) = _
  rw [ite_eq_right nonzero,ite_eq_right notone,laneIndex,halfIndex]
  have entry : x.lanes.toList.getD lane.val 0 = x.lanes[lane] := by simp
  rw [entry]

theorem cell_half {kind : Kind} (x : Split.Operands kind) (lane : Fin 7) (high : Bool) :
    x.cell (2+2*lane.val+(if high then 1 else 0)) =
      Call.laneCell x.pointer (Call.slots x.index)[lane.val] high := by
  let j := 2+2*lane.val+(if high then 1 else 0)
  obtain ⟨nonzero,notone,laneIndex,halfIndex⟩ := coordinates lane.val high
  change (if j = 0 then _ else if j = 1 then _ else _) = _
  rw [ite_eq_right nonzero,ite_eq_right notone,laneIndex,halfIndex]
  have entry : (Call.slots x.index).toList.getD lane.val 0 = (Call.slots x.index)[lane.val] := by simp
  rw [entry]

theorem lanes {kind : Kind} (x : Split.Operands kind) (admissible : x.Admissible)
    (row : Native.Row babyBearModulus) (selected : row.kind = kind)
    (reads : ∀ j, j < Split.portCount kind → row.readWord j = x.read j) : row.readLanes = x.lanes := by
  apply Vector.ext
  intro l bound
  simp only [Native.Row.readLanes,Vector.getElem_ofFn,selected]
  by_cases live : l < Call.slotCount kind
  · rw [ite_eq_left live,reads (2+2*l) (by unfold Split.portCount; omega),
      reads (3+2*l) (by unfold Split.portCount; omega)]
    have highIndex : 3+2*l = 2+2*l+1 := by omega
    rw [highIndex]
    have low := read_half x ⟨l,bound⟩ false
    have high := read_half x ⟨l,bound⟩ true
    simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at low high
    rw [low,high,Word.ofBitVec_value,Word.ofBitVec_value]
    simp only [Call.half,Bool.false_eq_true,↓reduceIte,BitVec.toNat_ofNat]
    change x.lanes[l]%2^32+2^32*(x.lanes[l]/2^32%2^32) = x.lanes[l]
    have fits := admissible.lanes ⟨l,bound⟩
    change x.lanes[l] < 2^64 at fits
    have highFits : x.lanes[l]/2^32 < 2^32 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa using fits)
    rw [Nat.mod_eq_of_lt highFits]
    exact Nat.mod_add_div _ _
  · rw [ite_eq_right live]
    exact (admissible.unused ⟨l,bound⟩ (by change Call.slotCount kind ≤ l; omega)).symm

end Airbender.Compiler.WorkerCompleteness.SplitViews
