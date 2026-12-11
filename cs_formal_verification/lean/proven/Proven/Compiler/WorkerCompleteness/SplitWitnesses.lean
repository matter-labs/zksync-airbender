module
public import Proven.Compiler.WorkerCompleteness.SplitComplete

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.SplitWitnesses
open Arithmetic Trace Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def index : Kind → Fin 361
  | .columnParity => 0 | .thetaRho => 5 | .chi5 => 10

def lanes (kind : Kind) : Vector Nat 7 :=
  Vector.ofFn fun lane => if lane.val < Call.slotCount kind then lane.val+1 else 0

def previous (kind : Kind) (j : Nat) : Nat := match kind with
  | .columnParity => 524287
  | .thetaRho | .chi5 => 524291-4*Split.distance kind (index kind).val j

def operands (kind : Kind) : Split.Operands kind :=
  ⟨index kind,(by cases kind <;> kernel_rfl),0x400000,lanes kind,previous kind,524289⟩

theorem admissible (kind : Kind) : (operands kind).Admissible := by
  constructor
  · change 4194304%256 = 0
    decide
  · intro lane
    change (lanes kind)[lane.val] < 2^64
    rw [lanes,Vector.getElem_ofFn]
    change (if lane.val < Call.slotCount kind then lane.val+1 else 0) < 2^64
    have bound := lane.isLt
    split <;> omega
  · intro lane unused
    change (lanes kind)[lane.val] = 0
    rw [lanes,Vector.getElem_ofFn]
    change (if lane.val < Call.slotCount kind then lane.val+1 else 0) = 0
    exact ite_eq_right (Nat.not_lt_of_ge unused)
  · change 524289%4 = 1
    decide
  · change 524289+2 < 524288*524288
    decide
  · intro j bound
    cases kind with
    | columnParity => change 524287 < 524291; decide
    | thetaRho =>
      change j < 16 at bound
      interval_cases j <;> decide +kernel
    | chi5 =>
      change j < 12 at bound
      interval_cases j <;> decide +kernel
  · intro j bound
    cases kind with
    | columnParity => rfl
    | thetaRho =>
      change j < 16 at bound
      interval_cases j <;> decide +kernel
    | chi5 =>
      change j < 12 at bound
      interval_cases j <;> decide +kernel
  · cases kind with
    | columnParity => exact Or.inl rfl
    | thetaRho =>
      right
      intro j bound
      change j < 16 at bound
      interval_cases j <;> decide +kernel
    | chi5 =>
      right
      intro j bound
      change j < 12 at bound
      interval_cases j <;> decide +kernel

theorem witness (kind : Kind) : Split.Example kind := by
  refine ⟨operands kind,admissible kind,rfl,?_,?_,?_⟩
  · cases kind <;> rfl
  · cases kind <;> rfl
  · cases kind with
    | columnParity => exact SplitComplete.complete _ (admissible _) (SplitComplete.parity _ (admissible _))
    | thetaRho => exact SplitComplete.complete _ (admissible _) (SplitComplete.theta _ (admissible _))
    | chi5 => exact SplitComplete.complete _ (admissible _) (SplitComplete.chi _ (admissible _))

end Airbender.Compiler.WorkerCompleteness.SplitWitnesses
