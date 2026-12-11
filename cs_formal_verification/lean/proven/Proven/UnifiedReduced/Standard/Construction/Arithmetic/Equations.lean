module
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Certificate
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Interpretation
public import Proven.UnifiedReduced.Standard.Construction.Arithmetic.Residuals

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Arithmetic
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem equation (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (pcFits : s.pc < 4294967296) (i : Fin 120) :
    ((Modular.FrameConstruction.equations profile)[i.val]?.getD (.const 0)).eval
      (Verification.environment (s.frame.apply (assignment mode s.pc args))) = 0 := by
  have entry := List.all_eq_true.mp (checked profile mode) i.val (List.mem_range.mpr i.isLt)
  obtain ⟨abc, identity⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨ab, residualScope⟩ := Bool.and_eq_true_iff.mp abc
  obtain ⟨originalScope, newScope⟩ := Bool.and_eq_true_iff.mp ab
  have equality := equal_sound identity (fun j : Fin 137 => s.frame.apply (assignment mode s.pc args) j.val)
  rw [Nop.polynomial_value _ _ newScope, Nop.polynomial_value _ _ residualScope,
    interpreted mode s args _ (fun j hj => of_decide_eq_true
      (List.all_eq_true.mp originalScope j hj))] at equality
  exact equality.trans (residual_zero profile mode s args pcFits i.val)

/-- All 120 imported scalar equations for ADD/SUB/TRIADD/ADDI/LUI/AUIPC follow
    from the explicit RV32 arithmetic construction and natural frame parameters. -/
theorem equations (profile : Profile) (mode : Mode) (s : Parameters) (args : Arguments)
    (pcFits : s.pc < 4294967296) (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (s.frame.apply (assignment mode s.pc args))) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hi : i < 120 := by simpa only [equations_length] using bound
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some, List.get_eq_getElem] using
    equation profile mode s args pcFits ⟨i, hi⟩

end Airbender.UnifiedReduced.Standard.Construction.Arithmetic
