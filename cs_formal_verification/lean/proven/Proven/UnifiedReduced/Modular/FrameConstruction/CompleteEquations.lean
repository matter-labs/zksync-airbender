module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Exceptional

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem equation (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (valid : frame.Valid profile) (i : Fin 120) :
    ((equations profile)[i.val]?.getD (.const 0)).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  by_cases changed : i.val ∈ exceptional
  · rcases i with ⟨i, bound⟩
    simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at changed
    rcases changed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exceptional85 profile op a b old frame valid
    · exact exceptional86 profile op a b old frame valid
    · exact exceptional89 profile op a b old frame valid
    · exact exceptional90 profile op a b old frame valid
    · exact exceptional116 profile op a b old frame valid
    · exact exceptional117 profile op a b old frame valid
    · exact exceptional118 profile op a b old frame valid
    · exact exceptional119 profile op a b old frame valid
  · exact ordinary profile op a b old frame i.val i.isLt changed

/-- All scalar assertions hold at arbitrary architectural PC, clocks, and register indices. -/
theorem Parameters.equations (s : Parameters) (profile : Standard.Profile)
    (op : Opcode) (a b old : BitVec 32) (setup : Table (ZMod profile.modulus) (fields 10)) :
    ∀ e ∈ FlatOperation.constraints (Standard.importedConstraints profile setup),
      e.eval (Verification.environment (s.frame.apply (Construction.assignment op a b old))) = 0 := by
  rw [equations_setup]
  intro e member
  obtain ⟨⟨i, bound⟩, rfl⟩ := List.mem_iff_get.mp member
  have hi : i < 120 := by simpa only [equations_length] using bound
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some, List.get_eq_getElem] using
    equation profile op a b old s.frame (s.valid profile) ⟨i, hi⟩

end Airbender.UnifiedReduced.Modular.FrameConstruction
