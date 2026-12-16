module
public import Proven.Compiler.SourceCorrespondence
public import Proven.Compiler.NativeExtension.Bigint
public import Proven.Compiler.WorkerConstraints.Bigint
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness
open NativeArithmetic
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

/-- Invert the actual native input bank: scalar columns, nineteen clock
    triples, then the three retained multiplicity coordinates. -/
def sourceSlot (i : Nat) : Fin 276 := Fin.ofNat 276 <|
  if i < 216 then i else if i < 273 then
    if (i - 216) % 3 = 2 then 216 + (i - 216) / 3
    else 238 + 2 * ((i - 216) / 3) + (i - 216) % 3
  else i - 38

private theorem slot_checked :
    (List.range 276).all (fun i => decide ((inputLogicalIndices[(sourceSlot i).val]?).getD 0 = i)) = true := by
  kernel_rfl

theorem input_agrees (logical : Nat → F) (i : Nat) (bound : i < 276) :
    inputValues logical (sourceSlot i) = logical i := by
  have checked := of_decide_eq_true (List.all_eq_true.mp slot_checked i (List.mem_range.mpr bound))
  exact congrArg logical checked

theorem scope_checked :
    (FlatOperation.constraints (WorkerConstraints.constraints .bigint)).all (fun e =>
      (CleanExpression.inputs e).all (fun i => decide (i < 276))) = true := by kernel_rfl

end Airbender.Compiler.NativeExtension.Bigint.SourceCompleteness
