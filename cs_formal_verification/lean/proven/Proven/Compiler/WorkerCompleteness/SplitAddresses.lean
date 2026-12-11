module
public import Proven.Compiler.WorkerCompleteness.SplitViews

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.SplitAddresses
open Arithmetic Trace Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
local notation "F" => ZMod babyBearModulus

theorem lane_address (pointer : BitVec 32) (aligned : pointer.toNat%256 = 0) (slot : Fin 31) (high : Bool) :
    Nat.pair 1 (Nat.pair (((Word.ofBitVec pointer).lo : F)+8*(slot.val : F)+(if high then 4 else 0)).val
      ((Word.ofBitVec pointer).hi : F).val) = (Call.laneCell pointer slot high).addressCode := by
  have bounds := Word.ofBitVec_bound pointer
  have lo : ((Word.ofBitVec pointer).lo : F).val = (Word.ofBitVec pointer).lo :=
    ZMod.val_natCast_of_lt (lt_trans bounds.1 (by decide : limbBase < babyBearModulus))
  have hi : ((Word.ofBitVec pointer).hi : F).val = (Word.ofBitVec pointer).hi :=
    ZMod.val_natCast_of_lt (lt_trans bounds.2 (by decide : limbBase < babyBearModulus))
  have lowAligned : (Word.ofBitVec pointer).lo%256 = 0 := by
    change (pointer.toNat%65536)%256 = 0
    omega
  have h := RowProofs.lane_address_code (base := ((Word.ofBitVec pointer).lo : F))
    (high8 := ((Word.ofBitVec pointer).hi : F)) (slot := slot) high
    (by rw [lo]; exact bounds.1) (by rw [hi]; exact bounds.2) (by rw [lo]; exact lowAligned)
  have roundtrip : (Word.mk (Word.ofBitVec pointer).lo (Word.ofBitVec pointer).hi).toBitVec = pointer := Word.ofBitVec_roundtrip pointer
  simpa only [lo,hi,roundtrip] using h

theorem parity_lane (x : Split.Operands .columnParity) (admissible : x.Admissible) (lane : Fin 6) (high : Bool) :
    (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort lane high)).address.code (Parity.assignment (SplitInputs.input x)) =
      (Call.laneCell x.pointer (Call.slots x.index)[lane.val] high).addressCode := by
  rw [Keccak.Split.ColumnParity.Proofs.lane_address]
  have low : Parity.assignment (SplitInputs.input x) 13 = ((Word.ofBitVec x.pointer).lo : F) := rfl
  have highWord : Parity.assignment (SplitInputs.input x) 14 = ((Word.ofBitVec x.pointer).hi : F) := rfl
  have slot : Parity.assignment (SplitInputs.input x) (7+lane.val) = (SetupProofs.slotNat x.index.val lane.val : F) := by
    fin_cases lane <;> rfl
  rw [low,highWord,slot,SetupProofs.slotNat_eq x.index.isLt (Nat.lt_of_lt_of_le lane.isLt (by decide : 6 ≤ 7))]
  exact lane_address x.pointer admissible.aligned _ high

theorem parity (x : Split.Operands .columnParity) (admissible : x.Admissible) (i : Fin 14) :
    (readToken (Parity.assignment (SplitInputs.input x)) ((⟨.columnParity,Parity.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).address = (x.cell i.val).addressCode := by
  fin_cases i
  · rfl
  · rfl
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨0,by decide⟩ false)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*0+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨0,by decide⟩ false]
    exact parity_lane x admissible ⟨0,by decide⟩ false
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨0,by decide⟩ true)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*0+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨0,by decide⟩ true]
    exact parity_lane x admissible ⟨0,by decide⟩ true
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨1,by decide⟩ false)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*1+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨1,by decide⟩ false]
    exact parity_lane x admissible ⟨1,by decide⟩ false
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨1,by decide⟩ true)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*1+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨1,by decide⟩ true]
    exact parity_lane x admissible ⟨1,by decide⟩ true
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨2,by decide⟩ false)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*2+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨2,by decide⟩ false]
    exact parity_lane x admissible ⟨2,by decide⟩ false
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨2,by decide⟩ true)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*2+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨2,by decide⟩ true]
    exact parity_lane x admissible ⟨2,by decide⟩ true
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨3,by decide⟩ false)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*3+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨3,by decide⟩ false]
    exact parity_lane x admissible ⟨3,by decide⟩ false
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨3,by decide⟩ true)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*3+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨3,by decide⟩ true]
    exact parity_lane x admissible ⟨3,by decide⟩ true
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨4,by decide⟩ false)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*4+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨4,by decide⟩ false]
    exact parity_lane x admissible ⟨4,by decide⟩ false
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨4,by decide⟩ true)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*4+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨4,by decide⟩ true]
    exact parity_lane x admissible ⟨4,by decide⟩ true
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨5,by decide⟩ false)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*5+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨5,by decide⟩ false]
    exact parity_lane x admissible ⟨5,by decide⟩ false
  · change (Keccak.Split.ColumnParity.Proofs.port (Keccak.Split.ColumnParity.Proofs.lanePort ⟨5,by decide⟩ true)).address.code (Parity.assignment (SplitInputs.input x)) =
        (x.cell (2+2*5+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨5,by decide⟩ true]
    exact parity_lane x admissible ⟨5,by decide⟩ true

theorem theta_lane (x : Split.Operands .thetaRho) (admissible : x.Admissible) (lane : Fin 7) (high : Bool) :
    (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort lane high)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
      (Call.laneCell x.pointer (Call.slots x.index)[lane.val] high).addressCode := by
  rw [Keccak.Split.ThetaRho.Proofs.lane_address]
  have low : ThetaFull.assignment (SplitInputs.input x) 14 = ((Word.ofBitVec x.pointer).lo : F) := rfl
  have highWord : ThetaFull.assignment (SplitInputs.input x) 15 = ((Word.ofBitVec x.pointer).hi : F) := rfl
  have slot : ThetaFull.assignment (SplitInputs.input x) (7+lane.val) = (SetupProofs.slotNat x.index.val lane.val : F) := by
    fin_cases lane <;> rfl
  rw [low,highWord,slot,SetupProofs.slotNat_eq x.index.isLt (Nat.lt_of_lt_of_le lane.isLt (by decide : 7 ≤ 7))]
  exact lane_address x.pointer admissible.aligned _ high

theorem theta (x : Split.Operands .thetaRho) (admissible : x.Admissible) (i : Fin 16) :
    (readToken (ThetaFull.assignment (SplitInputs.input x)) ((⟨.thetaRho,ThetaFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).address = (x.cell i.val).addressCode := by
  fin_cases i
  · rfl
  · rfl
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨0,by decide⟩ false)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*0+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨0,by decide⟩ false]
    exact theta_lane x admissible ⟨0,by decide⟩ false
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨0,by decide⟩ true)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*0+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨0,by decide⟩ true]
    exact theta_lane x admissible ⟨0,by decide⟩ true
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨1,by decide⟩ false)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*1+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨1,by decide⟩ false]
    exact theta_lane x admissible ⟨1,by decide⟩ false
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨1,by decide⟩ true)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*1+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨1,by decide⟩ true]
    exact theta_lane x admissible ⟨1,by decide⟩ true
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨2,by decide⟩ false)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*2+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨2,by decide⟩ false]
    exact theta_lane x admissible ⟨2,by decide⟩ false
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨2,by decide⟩ true)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*2+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨2,by decide⟩ true]
    exact theta_lane x admissible ⟨2,by decide⟩ true
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨3,by decide⟩ false)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*3+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨3,by decide⟩ false]
    exact theta_lane x admissible ⟨3,by decide⟩ false
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨3,by decide⟩ true)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*3+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨3,by decide⟩ true]
    exact theta_lane x admissible ⟨3,by decide⟩ true
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨4,by decide⟩ false)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*4+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨4,by decide⟩ false]
    exact theta_lane x admissible ⟨4,by decide⟩ false
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨4,by decide⟩ true)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*4+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨4,by decide⟩ true]
    exact theta_lane x admissible ⟨4,by decide⟩ true
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨5,by decide⟩ false)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*5+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨5,by decide⟩ false]
    exact theta_lane x admissible ⟨5,by decide⟩ false
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨5,by decide⟩ true)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*5+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨5,by decide⟩ true]
    exact theta_lane x admissible ⟨5,by decide⟩ true
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨6,by decide⟩ false)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*6+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨6,by decide⟩ false]
    exact theta_lane x admissible ⟨6,by decide⟩ false
  · change (Keccak.Split.ThetaRho.Proofs.port (Keccak.Split.ThetaRho.Proofs.lanePort ⟨6,by decide⟩ true)).address.code (ThetaFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*6+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨6,by decide⟩ true]
    exact theta_lane x admissible ⟨6,by decide⟩ true

theorem chi_lane (x : Split.Operands .chi5) (admissible : x.Admissible) (lane : Fin 5) (high : Bool) :
    (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort lane high)).address.code (ChiFull.assignment (SplitInputs.input x)) =
      (Call.laneCell x.pointer (Call.slots x.index)[lane.val] high).addressCode := by
  rw [Keccak.Split.Chi5.Proofs.lane_address]
  have low : ChiFull.assignment (SplitInputs.input x) 12 = ((Word.ofBitVec x.pointer).lo : F) := rfl
  have highWord : ChiFull.assignment (SplitInputs.input x) 13 = ((Word.ofBitVec x.pointer).hi : F) := rfl
  have slot : ChiFull.assignment (SplitInputs.input x) (7+lane.val) = (SetupProofs.slotNat x.index.val lane.val : F) := by
    fin_cases lane <;> rfl
  rw [low,highWord,slot,SetupProofs.slotNat_eq x.index.isLt (Nat.lt_of_lt_of_le lane.isLt (by decide : 5 ≤ 7))]
  exact lane_address x.pointer admissible.aligned _ high

theorem chi (x : Split.Operands .chi5) (admissible : x.Admissible) (i : Fin 12) :
    (readToken (ChiFull.assignment (SplitInputs.input x)) ((⟨.chi5,ChiFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).address = (x.cell i.val).addressCode := by
  fin_cases i
  · rfl
  · rfl
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨0,by decide⟩ false)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*0+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨0,by decide⟩ false]
    exact chi_lane x admissible ⟨0,by decide⟩ false
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨0,by decide⟩ true)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*0+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨0,by decide⟩ true]
    exact chi_lane x admissible ⟨0,by decide⟩ true
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨1,by decide⟩ false)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*1+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨1,by decide⟩ false]
    exact chi_lane x admissible ⟨1,by decide⟩ false
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨1,by decide⟩ true)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*1+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨1,by decide⟩ true]
    exact chi_lane x admissible ⟨1,by decide⟩ true
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨2,by decide⟩ false)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*2+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨2,by decide⟩ false]
    exact chi_lane x admissible ⟨2,by decide⟩ false
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨2,by decide⟩ true)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*2+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨2,by decide⟩ true]
    exact chi_lane x admissible ⟨2,by decide⟩ true
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨3,by decide⟩ false)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*3+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨3,by decide⟩ false]
    exact chi_lane x admissible ⟨3,by decide⟩ false
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨3,by decide⟩ true)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*3+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨3,by decide⟩ true]
    exact chi_lane x admissible ⟨3,by decide⟩ true
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨4,by decide⟩ false)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*4+(if false then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨4,by decide⟩ false]
    exact chi_lane x admissible ⟨4,by decide⟩ false
  · change (Keccak.Split.Chi5.Proofs.port (Keccak.Split.Chi5.Proofs.lanePort ⟨4,by decide⟩ true)).address.code (ChiFull.assignment (SplitInputs.input x)) =
        (x.cell (2+2*4+(if true then 1 else 0))).addressCode
    rw [SplitViews.cell_half x ⟨4,by decide⟩ true]
    exact chi_lane x admissible ⟨4,by decide⟩ true

end Airbender.Compiler.WorkerCompleteness.SplitAddresses
