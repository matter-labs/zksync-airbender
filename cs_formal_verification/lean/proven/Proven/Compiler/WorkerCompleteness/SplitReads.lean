module
public import Proven.Compiler.WorkerCompleteness.SplitInputs
public import Proven.KeccakSplit.Contract

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.SplitReads
open Arithmetic Trace Keccak.Split NonVacuous.KeccakSplitSpan
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
local notation "F" => ZMod babyBearModulus

def fieldWord (word : Word) : Word := ⟨(word.lo : F).val,(word.hi : F).val⟩

theorem fieldWord_eq (word : Word) (bounded : word.Bounded) : fieldWord word = word := by
  unfold fieldWord
  rw [ZMod.val_natCast_of_lt (lt_trans bounded.1 (by decide : limbBase < babyBearModulus)),
    ZMod.val_natCast_of_lt (lt_trans bounded.2 (by decide : limbBase < babyBearModulus))]

def expected (x : RowInput) (j : Nat) : Word := if j = 0 then ⟨controlAt x.call,0⟩ else x.read j

theorem control_bounded (x : RowInput) (call : x.call < 361) : (Word.mk (controlAt x.call) 0).Bounded :=
  ⟨by have h := SetupProofs.controlAt_lt call; change controlAt x.call < 65536; omega,by change 0 < 65536; decide⟩

theorem parity (x : RowInput) (call : x.call < 361) (words : ∀ j < 14, (x.read j).Bounded) :
    ∀ j (_bound : j < 14), (⟨.columnParity,Parity.assignment x⟩ : Native.Row babyBearModulus).readWord j = expected x j := by
  intro j bound
  rw [Keccak.Split.ColumnParity.Proofs.read_word (Parity.assignment x) j bound]
  interval_cases j
  · change fieldWord ⟨controlAt x.call,0⟩ = ⟨controlAt x.call,0⟩
    exact fieldWord_eq _ (control_bounded x call)
  · change fieldWord (x.read 1) = x.read 1
    exact fieldWord_eq _ (words 1 (by decide))
  · change fieldWord (x.read 2) = x.read 2
    exact fieldWord_eq _ (words 2 (by decide))
  · change fieldWord (x.read 3) = x.read 3
    exact fieldWord_eq _ (words 3 (by decide))
  · change fieldWord (x.read 4) = x.read 4
    exact fieldWord_eq _ (words 4 (by decide))
  · change fieldWord (x.read 5) = x.read 5
    exact fieldWord_eq _ (words 5 (by decide))
  · change fieldWord (x.read 6) = x.read 6
    exact fieldWord_eq _ (words 6 (by decide))
  · change fieldWord (x.read 7) = x.read 7
    exact fieldWord_eq _ (words 7 (by decide))
  · change fieldWord (x.read 8) = x.read 8
    exact fieldWord_eq _ (words 8 (by decide))
  · change fieldWord (x.read 9) = x.read 9
    exact fieldWord_eq _ (words 9 (by decide))
  · change fieldWord (x.read 10) = x.read 10
    exact fieldWord_eq _ (words 10 (by decide))
  · change fieldWord (x.read 11) = x.read 11
    exact fieldWord_eq _ (words 11 (by decide))
  · change fieldWord (x.read 12) = x.read 12
    exact fieldWord_eq _ (words 12 (by decide))
  · change fieldWord (x.read 13) = x.read 13
    exact fieldWord_eq _ (words 13 (by decide))

theorem theta (x : RowInput) (call : x.call < 361) (words : ∀ j < 16, (x.read j).Bounded) :
    ∀ j (_bound : j < 16), (⟨.thetaRho,ThetaFull.assignment x⟩ : Native.Row babyBearModulus).readWord j = expected x j := by
  intro j bound
  rw [Keccak.Split.ThetaRho.Proofs.read_word (ThetaFull.assignment x) j bound]
  interval_cases j
  · change fieldWord ⟨controlAt x.call,0⟩ = ⟨controlAt x.call,0⟩
    exact fieldWord_eq _ (control_bounded x call)
  · change fieldWord (x.read 1) = x.read 1
    exact fieldWord_eq _ (words 1 (by decide))
  · change fieldWord (x.read 2) = x.read 2
    exact fieldWord_eq _ (words 2 (by decide))
  · change fieldWord (x.read 3) = x.read 3
    exact fieldWord_eq _ (words 3 (by decide))
  · change fieldWord (x.read 4) = x.read 4
    exact fieldWord_eq _ (words 4 (by decide))
  · change fieldWord (x.read 5) = x.read 5
    exact fieldWord_eq _ (words 5 (by decide))
  · change fieldWord (x.read 6) = x.read 6
    exact fieldWord_eq _ (words 6 (by decide))
  · change fieldWord (x.read 7) = x.read 7
    exact fieldWord_eq _ (words 7 (by decide))
  · change fieldWord (x.read 8) = x.read 8
    exact fieldWord_eq _ (words 8 (by decide))
  · change fieldWord (x.read 9) = x.read 9
    exact fieldWord_eq _ (words 9 (by decide))
  · change fieldWord (x.read 10) = x.read 10
    exact fieldWord_eq _ (words 10 (by decide))
  · change fieldWord (x.read 11) = x.read 11
    exact fieldWord_eq _ (words 11 (by decide))
  · change fieldWord (x.read 12) = x.read 12
    exact fieldWord_eq _ (words 12 (by decide))
  · change fieldWord (x.read 13) = x.read 13
    exact fieldWord_eq _ (words 13 (by decide))
  · change fieldWord (x.read 14) = x.read 14
    exact fieldWord_eq _ (words 14 (by decide))
  · change fieldWord (x.read 15) = x.read 15
    exact fieldWord_eq _ (words 15 (by decide))

theorem chi (x : RowInput) (call : x.call < 361) (words : ∀ j < 12, (x.read j).Bounded) :
    ∀ j (_bound : j < 12), (⟨.chi5,ChiFull.assignment x⟩ : Native.Row babyBearModulus).readWord j = expected x j := by
  intro j bound
  rw [Keccak.Split.Chi5.Proofs.read_word (ChiFull.assignment x) j bound]
  interval_cases j
  · change fieldWord ⟨controlAt x.call,0⟩ = ⟨controlAt x.call,0⟩
    exact fieldWord_eq _ (control_bounded x call)
  · change fieldWord (x.read 1) = x.read 1
    exact fieldWord_eq _ (words 1 (by decide))
  · change fieldWord (x.read 2) = x.read 2
    exact fieldWord_eq _ (words 2 (by decide))
  · change fieldWord (x.read 3) = x.read 3
    exact fieldWord_eq _ (words 3 (by decide))
  · change fieldWord (x.read 4) = x.read 4
    exact fieldWord_eq _ (words 4 (by decide))
  · change fieldWord (x.read 5) = x.read 5
    exact fieldWord_eq _ (words 5 (by decide))
  · change fieldWord (x.read 6) = x.read 6
    exact fieldWord_eq _ (words 6 (by decide))
  · change fieldWord (x.read 7) = x.read 7
    exact fieldWord_eq _ (words 7 (by decide))
  · change fieldWord (x.read 8) = x.read 8
    exact fieldWord_eq _ (words 8 (by decide))
  · change fieldWord (x.read 9) = x.read 9
    exact fieldWord_eq _ (words 9 (by decide))
  · change fieldWord (x.read 10) = x.read 10
    exact fieldWord_eq _ (words 10 (by decide))
  · change fieldWord (x.read 11) = x.read 11
    exact fieldWord_eq _ (words 11 (by decide))

end Airbender.Compiler.WorkerCompleteness.SplitReads
