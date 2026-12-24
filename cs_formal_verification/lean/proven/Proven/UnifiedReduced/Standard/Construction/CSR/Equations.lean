module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Data
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Equations

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
open Compiler Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem equation (profile : Profile) (s : Parameters) (args : Arguments) (i : Fin 120) :
    ((Modular.FrameConstruction.equations profile)[i.val]?.getD (.const 0)).eval
      (Verification.environment (assignment profile s args)) = 0 := by
  have entry := List.all_eq_true.mp (checked profile) i.val (List.mem_range.mpr i.isLt)
  obtain ⟨scopes, identity⟩ := Bool.and_eq_true_iff.mp entry
  obtain ⟨newScope, residualScope⟩ := Bool.and_eq_true_iff.mp scopes
  have equality := equal_sound identity (fun j : Fin 137 => s.frame.apply (raw args) j.val)
  rw [Nop.polynomial_value _ _ newScope, Nop.polynomial_value _ _ residualScope,
    substitute_eval] at equality
  exact equality.trans ((Bytes.frame_residual profile s.frame (raw args) i.val).trans
    (Nop.residual_zero profile s.frame (s.valid profile) i.val))

theorem equations (profile : Profile) (s : Parameters) (args : Arguments)
    (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (assignment profile s args)) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hiBound : i < 120 := by simpa only [equations_length] using bound
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some, List.get_eq_getElem] using
    equation profile s args ⟨i, hiBound⟩

theorem framed (profile : Profile) (frame : Frame (ZMod profile.modulus)) (base : Nat → ZMod profile.modulus) :
    frame.apply (materialize profile (frame.apply base)) = materialize profile (frame.apply base) := by
  funext i
  unfold Frame.apply
  split <;> rfl

end Airbender.UnifiedReduced.Standard.Construction.CSR
