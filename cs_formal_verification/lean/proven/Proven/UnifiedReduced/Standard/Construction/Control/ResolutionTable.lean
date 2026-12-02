module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Standard.Construction.Control.Natural

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Control
set_option warningAsError true

def resolve (tag : Nat) (firstNegative secondNegative unsignedLT equal : Bool) : Nat :=
  let signedLT := if firstNegative && !secondNegative then true
    else if !firstNegative && secondNegative then false else unsignedLT
  let flag := match tag with
    | 0 => equal | 1 => !equal | 2 | 4 => signedLT | 3 | 6 => unsignedLT
    | 5 => !signedLT | _ => !unsignedLT
  if flag then 1 else 0

theorem key_resolution (tag : Fin 8) (a b c d : Fin 2) :
    Verification.conditionalValue (Setup.conditionalKey (b.val + 2 * a.val + 4 * c.val + 8 * d.val + 16 * tag.val)) =
      resolve tag.val (a.val == 1) (b.val == 1) (c.val == 1) (d.val == 1) := by
  fin_cases tag <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> kernel_rfl

end Airbender.UnifiedReduced.Standard.Construction.Control
