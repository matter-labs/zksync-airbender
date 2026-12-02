module
public import Proven.Compiler.StandaloneCompleteness.Gates
public import Proven.InitsTeardowns.Claims
public import Proven.Arithmetic.Word

@[expose] public section
namespace Airbender.InitsTeardowns.Native.Completeness
open Trace Arithmetic Compiler Compiler.NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def assignment (data : Data) (row column : Nat) : F :=
  if column < 32 then
    let set := Fin.ofNat 8 (column/4)
    let position := Fin.ofNat 16777216 row
    let word := Word.ofBitVec (data.word set position)
    let time := (data.time set position).toNat
    match column%4 with
    | 0 => (word.lo : F) | 1 => (word.hi : F)
    | 2 => (time%524288 : Nat) | _ => (time/524288 : Nat)
  else 0

def witness (data : Data) : Witness babyBearModulus importedLayout := ⟨data.tops,assignment data⟩

def physical (data : Data) (row : Nat) : GKRAddress → F
  | .BaseLayerMemory column => assignment data row column
  | _ => 0

theorem placement (data : Data) (row : Nat) :
    PlacementAgreement importedLayoutCircuit (physical data row) ((witness data).assignment row) := by
  have checked : importedLayoutCircuit.placement_data.entries.toList.all
      (fun entry => decide (entry.2 = .BaseLayerMemory entry.1)) = true := by kernel_rfl
  intro entry member
  have same := of_decide_eq_true (List.all_eq_true.mp checked entry (by simpa using member))
  rw [same]
  rfl

theorem word_limb (word : BitVec 32) :
    (((Word.ofBitVec word).lo : F).val,((Word.ofBitVec word).hi : F).val) =
      ((Word.ofBitVec word).lo,(Word.ofBitVec word).hi) := by
  have bounds := Word.ofBitVec_bound word
  rw [ZMod.val_natCast_of_lt (lt_trans bounds.1 (by decide : limbBase < babyBearModulus)),
    ZMod.val_natCast_of_lt (lt_trans bounds.2 (by decide : limbBase < babyBearModulus))]

theorem payload (data : Data) (set : Fin 8) (row : Fin 16777216) :
    rawPair (assignment data row.val) importedLayout.sets[set.val].timestamp =
      WorkerCompleteness.clock (data.time set row).toNat ∧
    pairCode (assignment data row.val) importedLayout.sets[set.val].value =
      Nat.pair (Word.ofBitVec (data.word set row)).lo (Word.ofBitVec (data.word set row)).hi := by
  have position : Fin.ofNat 16777216 row.val = row := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt row.isLt
  fin_cases set
  · change
      (assignment data row.val 2,assignment data row.val 3) = WorkerCompleteness.clock (data.time 0 row).toNat ∧
      Nat.pair (assignment data row.val 0).val (assignment data row.val 1).val =
        Nat.pair (Word.ofBitVec (data.word 0 row)).lo (Word.ofBitVec (data.word 0 row)).hi
    change
      (((((data.time 0 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 0 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 0 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 0 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 0 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 0 row)).lo (Word.ofBitVec (data.word 0 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 0 row))⟩
  · change
      (assignment data row.val 6,assignment data row.val 7) = WorkerCompleteness.clock (data.time 1 row).toNat ∧
      Nat.pair (assignment data row.val 4).val (assignment data row.val 5).val =
        Nat.pair (Word.ofBitVec (data.word 1 row)).lo (Word.ofBitVec (data.word 1 row)).hi
    change
      (((((data.time 1 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 1 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 1 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 1 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 1 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 1 row)).lo (Word.ofBitVec (data.word 1 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 1 row))⟩
  · change
      (assignment data row.val 10,assignment data row.val 11) = WorkerCompleteness.clock (data.time 2 row).toNat ∧
      Nat.pair (assignment data row.val 8).val (assignment data row.val 9).val =
        Nat.pair (Word.ofBitVec (data.word 2 row)).lo (Word.ofBitVec (data.word 2 row)).hi
    change
      (((((data.time 2 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 2 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 2 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 2 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 2 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 2 row)).lo (Word.ofBitVec (data.word 2 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 2 row))⟩
  · change
      (assignment data row.val 14,assignment data row.val 15) = WorkerCompleteness.clock (data.time 3 row).toNat ∧
      Nat.pair (assignment data row.val 12).val (assignment data row.val 13).val =
        Nat.pair (Word.ofBitVec (data.word 3 row)).lo (Word.ofBitVec (data.word 3 row)).hi
    change
      (((((data.time 3 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 3 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 3 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 3 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 3 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 3 row)).lo (Word.ofBitVec (data.word 3 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 3 row))⟩
  · change
      (assignment data row.val 18,assignment data row.val 19) = WorkerCompleteness.clock (data.time 4 row).toNat ∧
      Nat.pair (assignment data row.val 16).val (assignment data row.val 17).val =
        Nat.pair (Word.ofBitVec (data.word 4 row)).lo (Word.ofBitVec (data.word 4 row)).hi
    change
      (((((data.time 4 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 4 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 4 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 4 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 4 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 4 row)).lo (Word.ofBitVec (data.word 4 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 4 row))⟩
  · change
      (assignment data row.val 22,assignment data row.val 23) = WorkerCompleteness.clock (data.time 5 row).toNat ∧
      Nat.pair (assignment data row.val 20).val (assignment data row.val 21).val =
        Nat.pair (Word.ofBitVec (data.word 5 row)).lo (Word.ofBitVec (data.word 5 row)).hi
    change
      (((((data.time 5 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 5 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 5 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 5 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 5 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 5 row)).lo (Word.ofBitVec (data.word 5 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 5 row))⟩
  · change
      (assignment data row.val 26,assignment data row.val 27) = WorkerCompleteness.clock (data.time 6 row).toNat ∧
      Nat.pair (assignment data row.val 24).val (assignment data row.val 25).val =
        Nat.pair (Word.ofBitVec (data.word 6 row)).lo (Word.ofBitVec (data.word 6 row)).hi
    change
      (((((data.time 6 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 6 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 6 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 6 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 6 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 6 row)).lo (Word.ofBitVec (data.word 6 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 6 row))⟩
  · change
      (assignment data row.val 30,assignment data row.val 31) = WorkerCompleteness.clock (data.time 7 row).toNat ∧
      Nat.pair (assignment data row.val 28).val (assignment data row.val 29).val =
        Nat.pair (Word.ofBitVec (data.word 7 row)).lo (Word.ofBitVec (data.word 7 row)).hi
    change
      (((((data.time 7 (Fin.ofNat 16777216 row.val)).toNat%524288 : Nat) : F)),((((data.time 7 (Fin.ofNat 16777216 row.val)).toNat/524288 : Nat) : F))) =
        WorkerCompleteness.clock (data.time 7 row).toNat ∧
      Nat.pair (((Word.ofBitVec (data.word 7 (Fin.ofNat 16777216 row.val))).lo : F).val)
        (((Word.ofBitVec (data.word 7 (Fin.ofNat 16777216 row.val))).hi : F).val) =
        Nat.pair (Word.ofBitVec (data.word 7 row)).lo (Word.ofBitVec (data.word 7 row)).hi
    rw [position]
    exact ⟨rfl,congrArg (fun limbs : Nat×Nat => Nat.pair limbs.1 limbs.2) (word_limb (data.word 7 row))⟩

theorem token_image (data : Data) (admissible : data.Admissible) (set : Fin 8) (row : Fin 16777216) :
    initToken (p := babyBearModulus) importedLayout data.tops[set.val] row.val = (cell data set row).initialToken 0 ∧
    teardownToken importedLayout importedLayout.sets[set.val] data.tops[set.val] row.val ((witness data).assignment row.val) =
      terminal data set row := by
  have top : data.tops[set.val] < maxTopBit := admissible.2 _ (by simp)
  have shape : Proofs.Shape importedLayout := ⟨rfl,Or.inr rfl⟩
  refine ⟨Proofs.init_claim shape top row.isLt,?_⟩
  have fields := payload data set row
  unfold teardownToken terminal
  rw [Proofs.addressCode_eq shape top row.isLt]
  change (⟨(cell data set row).addressCode,
    rawPair (assignment data row.val) importedLayout.sets[set.val].timestamp,
    pairCode (assignment data row.val) importedLayout.sets[set.val].value⟩ : MemoryToken babyBearModulus) = _
  rw [fields.1,fields.2]

end Airbender.InitsTeardowns.Native.Completeness
