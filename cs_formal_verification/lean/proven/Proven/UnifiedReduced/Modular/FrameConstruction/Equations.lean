module
import all Mathlib.Data.List.Sort
public import Proven.UnifiedReduced.Modular.FrameConstruction.Transport
public import Proven.UnifiedReduced.Modular.FrameConstruction.Arithmetic
public import Proven.UnifiedReduced.Modular.RowConstruction
public import Proven.UnifiedReduced.Modular.Proth120Construction

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular Compiler
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def equations (profile : Standard.Profile) : List (Expression (ZMod profile.modulus)) :=
  FlatOperation.constraints (Standard.importedConstraints profile arithmeticSetup)

theorem equations_length (profile : Standard.Profile) : (equations profile).length = 120 := rfl

theorem equations_setup (profile : Standard.Profile) (setup : Table (ZMod profile.modulus) (fields 10)) :
    FlatOperation.constraints (Standard.importedConstraints profile setup) = equations profile := rfl

private theorem scope_checked (profile : Standard.Profile) :
    (equations profile).all (fun e => (CleanExpression.inputs e).all (fun i => decide (i < 137))) = true := by
  cases profile <;> kernel_rfl

theorem base_equations (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32) :
    ∀ e ∈ equations profile, e.eval (Verification.environment (Construction.assignment op a b old)) = 0 := by
  cases profile
  · exact Construction.babyBear_equations op a b old arithmeticSetup
  · exact Construction.proth120_equations op a b old arithmeticSetup

/-- The 112 scalar equations unaffected by architectural frame data remain valid. -/
theorem ordinary (profile : Standard.Profile) (op : Opcode) (a b old : BitVec 32)
    (frame : Frame (ZMod profile.modulus)) (i : Nat) (bound : i < 120) (unchanged : i ∉ exceptional) :
    ((equations profile)[i]?.getD (.const 0)).eval
      (Verification.environment (frame.apply (Construction.assignment op a b old))) = 0 := by
  have checked : check profile op = true := by
    cases profile
    · exact babyBear_checked op
    · exact proth120_checked op
  have entry := List.all_eq_true.mp checked i (List.mem_range.mpr bound)
  simp only [unchanged, ↓reduceIte] at entry
  have hi : i < (equations profile).length := by simpa only [equations_length] using bound
  have present : (equations profile)[i]?.getD (.const 0) ∈ equations profile := by
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.get_mem _ ⟨i, hi⟩
  have scope : ∀ j ∈ CleanExpression.inputs ((equations profile)[i]?.getD (.const 0)), j < 137 := by
    intro j member
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (scope_checked profile) _ present) j member)
  exact (transport op a b old frame _ scope entry).trans (base_equations profile op a b old _ present)

end Airbender.UnifiedReduced.Modular.FrameConstruction
