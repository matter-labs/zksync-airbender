module
public import Proven.Compiler.SourceCorrespondence
public import Proven.Compiler.NativeExtension.BlakeRound
public import Proven.Compiler.WorkerConstraints.BlakeRound
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Compiler.NativeExtension.BlakeRound.SourceCompleteness
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Inverse of the native bank: source values, 43 interleaved clock triples,
    then the three retained controller coordinates. -/
def sourceSlot (i : Nat) : Fin 763 := Fin.ofNat 763 <|
  if i < 632 then i else if i < 760 then
    if (i - 632) % 3 < 2 then 677 + 2 * ((i - 632) / 3) + (i - 632) % 3 else 632 + (i - 632) / 3
  else i - 86

private theorem slot_checked :
    (List.range 763).all (fun i => decide ((inputLogicalIndices[(sourceSlot i).val]?).getD 0 = i)) = true := by
  kernel_rfl

theorem input_agrees (logical : Nat → F) (i : Nat) (bound : i < 763) :
    inputValues logical (sourceSlot i) = logical i := by
  have checked := of_decide_eq_true (List.all_eq_true.mp slot_checked i (List.mem_range.mpr bound))
  exact congrArg logical checked

theorem scope_checked :
    (FlatOperation.constraints (WorkerConstraints.constraints .blakeRound)).all (fun e =>
      (CleanExpression.inputs e).all (fun i => decide (i < 763))) = true := by kernel_rfl

end Airbender.Compiler.NativeExtension.BlakeRound.SourceCompleteness
