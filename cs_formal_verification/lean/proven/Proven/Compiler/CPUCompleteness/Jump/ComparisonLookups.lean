module
public import Proven.Compiler.CPUCompleteness.Jump.LookupViews
public import Proven.Compiler.CPUCompleteness.Jump.Tables
public import Proven.UnifiedReduced.Standard.Construction.Comparison.Pooled

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump
open NativeArithmetic Trace UnifiedReduced Standard.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

attribute [local simp] Comparison.assignment Comparison.materialize Comparison.symbols Comparison.raw Comparison.cleanFrame Expression.eval Verification.environment Modular.FrameConstruction.Frame.apply
  Modular.FrameConstruction.columns Modular.FrameConstruction.coordinate Modular.FrameConstruction.Parameters.frame
  Arithmetic.v Arithmetic.add Arithmetic.mul Arithmetic.sub Arithmetic.word

theorem comparison_zero (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Comparison.Mode) (s : Modular.FrameConstruction.Parameters) (args : Comparison.Arguments)
    :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields11 (project viewMode (Comparison.assignment .babyBear mode s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view11]
  have small := Comparison.difference_bound mode args
  obtain ⟨index,member⟩ := zero_member initial program
    (Comparison.difference mode args%65536+Comparison.difference mode args/65536) (by omega)
  refine ⟨index,?_⟩
  simpa [fixedTuple,Comparison.zeroBit,Nat.cast_add] using member

theorem comparison_sign (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Comparison.Mode) (s : Modular.FrameConstruction.Parameters) (args : Comparison.Arguments) :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields12 (project viewMode (Comparison.assignment .babyBear mode s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view12]
  have small := args.first.isLt
  obtain ⟨index,member⟩ := sign_member initial program (args.first.toNat/65536) (by omega)
  refine ⟨index,?_⟩
  simpa [fixedTuple,Comparison.signFirst,Comparison.cleanLow] using member

theorem comparison_cleanup (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Comparison.Mode) (s : Modular.FrameConstruction.Parameters) (args : Comparison.Arguments) :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields14 (project viewMode (Comparison.assignment .babyBear mode s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view14]
  obtain ⟨index,member⟩ := cleanup_member initial program ((s.pc+4)%65536) (Nat.mod_lt _ (by decide))
  refine ⟨index,?_⟩
  simpa [fixedTuple,Comparison.signFirst,Comparison.cleanLow] using member

theorem comparison_conditional (initial : RV.State) (program : List RVMachineProgramEntry) (viewMode : Mode)
    (mode : Comparison.Mode) (s : Modular.FrameConstruction.Parameters) (args : Comparison.Arguments)
    :
    ∃ index, CPUWitnesses.JumpBranch.sourceFields13 (project viewMode (Comparison.assignment .babyBear mode s args)) =
      NativePublicSetup.rows initial program (.pooled .jumpBranchSlt) 0 index := by
  rw [fixed_view13]
  have first := args.first.isLt
  have second := (Comparison.right mode args).isLt
  have borrow := Comparison.borrow_high_bit mode args
  have equal := Comparison.zero_bit mode args
  have tag : mode.tag < 8 := by cases mode <;> decide
  let r := (Comparison.right mode args).toNat/65536
  let a := args.first.toNat/65536/32768
  let b := Arithmetic.borrowHigh args.first.toNat (Comparison.right mode args).toNat
  let z := Comparison.zeroBit mode args
  have hr : r < 65536 := by dsimp [r]; omega
  have ha : a < 2 := by dsimp [a]; omega
  have hb : b < 2 := by dsimp [b]; omega
  have hz : z < 2 := by dsimp [z]; omega
  obtain ⟨index,member⟩ := conditional_member initial program (fullKey r a b z mode.tag)
    (fullKey_bound r a b z mode.tag hr ha hb hz tag)
  rw [conditional_bridge r a b z mode.tag hr ha hb hz tag] at member
  refine ⟨index,?_⟩
  rw [← member]
  cases mode
  all_goals simp [fixedTuple,fullKey,shortKey,r,a,b,z,Comparison.result,Comparison.key,Comparison.readSecond,Comparison.readImmediate,Comparison.right,Comparison.Mode.immediate,Comparison.signFirst,Nat.cast_add,Nat.cast_mul]
  all_goals simp [Comparison.signRight,Comparison.right,Comparison.Mode.immediate,add_comm,add_left_comm,add_assoc,mul_comm]
  all_goals ring

end Airbender.Compiler.CPUCompleteness.Jump
