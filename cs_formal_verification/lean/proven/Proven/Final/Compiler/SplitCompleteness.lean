module
public import Human.Compiler.SplitCompleteness
public import Proven.Compiler.WorkerCompleteness.SplitWitnesses

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.Split
set_option warningAsError true

theorem parity_complete : ParityCompletenessClaim := fun x h => SplitComplete.complete x h (SplitComplete.parity x h)
theorem thetaRho_complete : ThetaRhoCompletenessClaim := fun x h => SplitComplete.complete x h (SplitComplete.theta x h)
theorem chi5_complete : Chi5CompletenessClaim := fun x h => SplitComplete.complete x h (SplitComplete.chi x h)

theorem parity_complete_satisfiable : ParityCompletenessSatisfiableClaim := SplitWitnesses.witness .columnParity
theorem thetaRho_complete_satisfiable : ThetaRhoCompletenessSatisfiableClaim := SplitWitnesses.witness .thetaRho
theorem chi5_complete_satisfiable : Chi5CompletenessSatisfiableClaim := SplitWitnesses.witness .chi5

end Airbender.Compiler.WorkerCompleteness.Split
