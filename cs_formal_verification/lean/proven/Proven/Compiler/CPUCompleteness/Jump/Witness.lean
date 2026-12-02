module
public import Proven.Compiler.CPUCompleteness.Jump.Complete

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness.Jump.Witness
set_option warningAsError true
set_option maxRecDepth 32768

/-- JALR clears its low target bit and retires with an intentionally discarded link. -/
def jumpBefore : RV.State where
  pc := 65532
  regFile r := if r = 1 then 65570 else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x00308067#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem _ := 0

def jumpAfter : RV.State := (jumpBefore.setReg 0 65536).setPC 65572

theorem jump_inputs : Inputs (jumpInstruction true 0 1 3) jumpBefore jumpAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem jump : JumpCompletenessSatisfiableClaim :=
  ⟨jumpBefore,jumpAfter,jump_inputs,rfl,by kernel_rfl,rfl,by kernel_rfl,
    jump_complete true 0 1 3 _ _ _ _ jump_inputs⟩

/-- Signed negative-vs-positive BLT takes the branch over a PC limb carry. -/
def branchBefore : RV.State where
  pc := 65532
  regFile r := if r = 1 then 4294967295 else if r = 2 then 1 else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x0020c463#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem _ := 0

def branchAfter : RV.State := {branchBefore with pc := 65540}

theorem branch_inputs : Inputs (.branch .lt 1 2 8) branchBefore branchAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem branch : BranchCompletenessSatisfiableClaim :=
  ⟨branchBefore,branchAfter,branch_inputs,rfl,by kernel_rfl,by kernel_rfl,rfl,
    branch_complete .lt 1 2 8 _ _ _ _ branch_inputs⟩

/-- SLTI interprets the full-width first operand as signed and writes one. -/
def comparisonBefore : RV.State where
  pc := 65532
  regFile r := if r = 1 then 4294967295 else 0
  rom address := if 65532 ≤ address.toNat ∧ address.toNat < 65536 then
    (0x0010a193#32).extractLsb' (8*(address.toNat-65532)) 8 else 0
  mem _ := 0

def comparisonAfter : RV.State := (comparisonBefore.setReg 3 1).nextInstr

theorem comparison_inputs : Inputs (comparisonInstruction false true 3 1 0 1) comparisonBefore comparisonAfter 524284 (fun _ => 0) := by
  refine ⟨by decide,by decide,fun _ => by decide,?_,?_⟩
  · kernel_rfl
  · kernel_rfl

theorem comparison : ComparisonCompletenessSatisfiableClaim :=
  ⟨comparisonBefore,comparisonAfter,by decide,comparison_inputs,rfl,by kernel_rfl,by kernel_rfl,
    comparison_complete_claim false true 3 1 0 1 (by decide) _ _ _ _ comparison_inputs⟩

end Airbender.Compiler.CPUCompleteness.Jump.Witness
