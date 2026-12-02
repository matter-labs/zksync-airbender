module
public import Proven.Compiler.CPUCompleteness.Jump.LookupViews
public import Proven.Compiler.CPUCompleteness.Jump.Tables
public import Proven.UnifiedReduced.Standard.Construction.Control.Pooled

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic Trace UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

attribute [local simp] Control.assignment Control.materialize Control.symbols Control.raw Control.cleanFrame
  Comparison.symbols Expression.eval Verification.environment Modular.FrameConstruction.Frame.apply
  Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate Modular.FrameConstruction.Parameters.frame
  Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub Arithmetic.word

theorem control_zero (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Control.Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters) (args : Control.Arguments)
    :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields11 (project viewMode (Control.assignment .babyBear mode zero s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view11]
  have small := Control.difference_bound mode s args
  obtain ⟨index,member⟩ := zero_member initial program
    (Control.difference mode s args%65536+Control.difference mode s args/65536) (by omega)
  refine ⟨index,?_⟩
  simpa [fixedTuple,Control.zeroBit,Nat.cast_add] using member

theorem control_sign (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Control.Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters) (args : Control.Arguments) :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields12 (project viewMode (Control.assignment .babyBear mode zero s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view12]
  have small := Control.first_bound mode args
  obtain ⟨index,member⟩ := sign_member initial program (Control.readFirst mode args/65536) (by omega)
  refine ⟨index,?_⟩
  simpa [fixedTuple] using member

theorem control_cleanup (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Control.Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters) (args : Control.Arguments) :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields14 (project viewMode (Control.assignment .babyBear mode zero s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view14]
  obtain ⟨index,member⟩ := cleanup_member initial program (Control.target mode s args%65536) (Nat.mod_lt _ (by decide))
  refine ⟨index,?_⟩
  simpa [fixedTuple] using member

theorem control_conditional (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Control.Mode) (zero : Bool) (s : Modular.FrameConstruction.Parameters) (args : Control.Arguments)
    (pcFits : s.pc+4 < 4294967296) :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields13 (project viewMode (Control.assignment .babyBear mode zero s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view13]
  have first := Control.first_bound mode args
  have second := Control.second_bound mode args
  have borrow := Control.high_borrow_bit mode s args pcFits
  have equal := Control.zero_bit mode s args
  have tag : mode.tag < 8 := by cases mode <;> decide
  let r := Control.readSecond mode args/65536
  let a := Control.readFirst mode args/65536/32768
  let b := Control.highBorrow mode s args
  let z := Control.zeroBit mode s args
  have hr : r < 65536 := by dsimp [r]; omega
  have ha : a < 2 := by dsimp [a]; omega
  have hb : b < 2 := by dsimp [b]; omega
  have hz : z < 2 := by dsimp [z]; omega
  obtain ⟨index,member⟩ := conditional_member initial program (fullKey r a b z mode.tag)
    (fullKey_bound r a b z mode.tag hr ha hb hz tag)
  rw [conditional_bridge r a b z mode.tag hr ha hb hz tag] at member
  refine ⟨index,?_⟩
  rw [← member]
  simp [fixedTuple,fullKey,shortKey,r,a,b,z,Control.resolved,Control.key,Nat.cast_add,Nat.cast_mul]
  ring

end Airbender.Compiler.CPUCompleteness.Jump
