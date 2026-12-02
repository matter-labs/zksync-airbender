module
public import Human.Compiler.CPUCompleteness
public import Proven.Compiler.CPUCompleteness.Jump.Witness

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness
set_option warningAsError true

theorem jumpBranchSlt_jump_complete : JumpCompletenessClaim := Jump.jump_complete
theorem jumpBranchSlt_jump_complete_satisfiable : JumpCompletenessSatisfiableClaim := Jump.Witness.jump
theorem jumpBranchSlt_branch_complete : BranchCompletenessClaim := Jump.branch_complete
theorem jumpBranchSlt_branch_complete_satisfiable : BranchCompletenessSatisfiableClaim := Jump.Witness.branch
theorem jumpBranchSlt_comparison_complete : ComparisonCompletenessClaim := Jump.comparison_complete_claim
theorem jumpBranchSlt_comparison_complete_satisfiable : ComparisonCompletenessSatisfiableClaim := Jump.Witness.comparison

end Airbender.Compiler.CPUCompleteness
