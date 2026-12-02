module
public import Human.Compiler.WorkerCompleteness
public import Proven.Compiler.WorkerCompleteness.Witnesses

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness
set_option warningAsError true

theorem bigint_complete : BigintCompletenessClaim := fun op carry => Proofs.complete (.bigint op carry)
theorem blakeG_complete : BlakeGCompletenessClaim := Proofs.complete .blakeG
theorem blakeRound_complete : BlakeRoundCompletenessClaim := fun round flags => Proofs.complete (.blakeRound round flags)

theorem bigint_complete_satisfiable : BigintCompletenessSatisfiableClaim := Proofs.witness 0
theorem blakeG_complete_satisfiable : BlakeGCompletenessSatisfiableClaim := Proofs.witness 1
theorem blakeRound_complete_satisfiable : BlakeRoundCompletenessSatisfiableClaim := Proofs.witness 2

end Airbender.Compiler.WorkerCompleteness
