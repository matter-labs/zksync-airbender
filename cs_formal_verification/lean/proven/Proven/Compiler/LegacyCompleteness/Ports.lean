module
public import Proven.Compiler.LegacyCompleteness.Inputs
public import Proven.Compiler.WorkerCompleteness.SplitClocks

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
open NativeArithmetic Arithmetic Trace NonVacuous NonVacuous.KeccakSpan WorkerCompleteness
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem previous_shape (w : Nat → F) (i : Fin 14) :
    (readToken w Keccak.importedConstraintsMemoryPorts[i.val]).time =
      (w (222+3*i.val),w (222+3*i.val+1)) := by
  fin_cases i <;> rfl

theorem previous (x : Operands) (i : Fin 14) :
    (readToken (Clock.assignment (input x)) Keccak.importedConstraintsMemoryPorts[i.val]).time =
      WorkerCompleteness.clock (x.previous i.val) := by
  rw [previous_shape]
  have fields := Trace.Construction.WorkerClock.previous_fields 222 14 x.invocation x.previous
    (KeccakSpan.RowInput.assignment (p := babyBearModulus) (Clock.baseline (input x))) i.val i.isLt (by decide)
  exact Prod.ext fields.1 fields.2.1

theorem write_shape (w : Nat → F) (i : Fin 14) :
    let row : Delegation.Row babyBearModulus := ⟨.keccak,w⟩
    (row.writeToken row.ports[i.val]).time = (w 1+2,w 2) := by
  fin_cases i <;> rfl

theorem writes (x : Operands) (h : x.Admissible) (i : Fin 14) :
    let row : Delegation.Row babyBearModulus := ⟨.keccak,Clock.assignment (input x)⟩
    (row.writeToken row.ports[i.val]).time = WorkerCompleteness.clock (x.invocation+2) := by
  dsimp only
  rw [write_shape]
  exact SplitClocks.write_time x.invocation h.clock

theorem lane_address (x : Operands) (h : x.Admissible) (lane : Fin 6) (high : Bool) :
    let slot := (input x).indices[lane.val]
    Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*(slot : F)+(if high then 4 else 0)).val
      ((Word.ofBitVec x.pointer).hi : F).val) =
      (Cell.ram (x.pointer+BitVec.ofNat 32 (8*slot+(if high then 4 else 0)))).addressCode := by
  have bound := Keccak.Controller.Proofs.rows_bound (Fin.ofNat 4096 (x.state.packed+2048)) lane
  exact SplitAddresses.lane_address x.pointer h.pointer ⟨(input x).indices[lane.val],bound⟩ high

theorem addresses (x : Operands) (h : x.Admissible) (i : Fin 14) :
    (readToken (Clock.assignment (input x)) Keccak.importedConstraintsMemoryPorts[i.val]).address =
      (x.cell i.val).addressCode := by
  fin_cases i
  · rfl
  · rfl
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[0] : F)+0).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[0]+0))).addressCode
    exact lane_address x h ⟨0,by decide⟩ false
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[0] : F)+4).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[0]+4))).addressCode
    exact lane_address x h ⟨0,by decide⟩ true
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[1] : F)+0).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[1]+0))).addressCode
    exact lane_address x h ⟨1,by decide⟩ false
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[1] : F)+4).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[1]+4))).addressCode
    exact lane_address x h ⟨1,by decide⟩ true
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[2] : F)+0).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[2]+0))).addressCode
    exact lane_address x h ⟨2,by decide⟩ false
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[2] : F)+4).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[2]+4))).addressCode
    exact lane_address x h ⟨2,by decide⟩ true
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[3] : F)+0).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[3]+0))).addressCode
    exact lane_address x h ⟨3,by decide⟩ false
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[3] : F)+4).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[3]+4))).addressCode
    exact lane_address x h ⟨3,by decide⟩ true
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[4] : F)+0).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[4]+0))).addressCode
    exact lane_address x h ⟨4,by decide⟩ false
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[4] : F)+4).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[4]+4))).addressCode
    exact lane_address x h ⟨4,by decide⟩ true
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[5] : F)+0).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[5]+0))).addressCode
    exact lane_address x h ⟨5,by decide⟩ false
  · change Nat.pair 1 (Nat.pair (((Word.ofBitVec x.pointer).lo : F)+8*((input x).indices[5] : F)+4).val
      ((Word.ofBitVec x.pointer).hi : F).val) = (Cell.ram (x.pointer+BitVec.ofNat 32 (8*(input x).indices[5]+4))).addressCode
    exact lane_address x h ⟨5,by decide⟩ true

end Airbender.Compiler.LegacyCompleteness
