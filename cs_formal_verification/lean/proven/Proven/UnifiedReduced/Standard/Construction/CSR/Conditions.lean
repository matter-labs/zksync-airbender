module
public import Proven.UnifiedReduced.Standard.Construction.CSR.CellCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Successful architectural reads supply the head word; no response oracle is
    assumed by the execution construction. -/
theorem head (before after : RV.State) (read : Bool) (r : RV.Reg)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction read r))
    (stepped : Proth120.step before = some after) :
    read = true → before.input.head? = some (before.input.headD 0) := by
  intro selected
  subst read
  unfold Proth120.step RV.stepAt at stepped
  split at stepped
  · rw [fetched] at stepped
    change RV.execAt Proth120.romEnd before (instruction true r) = some after at stepped
    simp only [instruction, ↓reduceIte] at stepped
    dsimp only [RV.execAt, RV.exec] at stepped
    cases input : before.input with
    | nil => simp only [input] at stepped; cases stepped
    | cons word rest => simp only [List.head?_cons, List.headD_cons]
  · cases stepped

end Airbender.UnifiedReduced.Standard.Construction.CSR
