module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Conditions

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The successful architectural step supplies this condition for the
    concrete host's own ROM boundary. -/
theorem head_field (profile : Profile) (before after : RV.State) (read : Bool) (r : RV.Reg)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction read r))
    (stepped : RV.stepAt (profile.romLimbs * 65536) before = some after) :
    read = true → before.input.head? = some (before.input.headD 0) := by
  intro selected
  subst read
  unfold RV.stepAt at stepped
  split at stepped
  · rw [fetched] at stepped
    change RV.execAt (profile.romLimbs * 65536) before (instruction true r) = some after at stepped
    simp only [instruction, ↓reduceIte] at stepped
    dsimp only [RV.execAt, RV.exec] at stepped
    cases input : before.input with
    | nil => simp only [input] at stepped; cases stepped
    | cons word rest => simp only [List.head?_cons, List.headD_cons]
  · cases stepped


end Airbender.UnifiedReduced.Standard.Construction.CSR
