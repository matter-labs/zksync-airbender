module
public import Test.Proof.Machine.RunFacts
public import Test.Proof.Machine.Deep
public import Proof.RV.FinalPlain
public import Proof.RV.FinalMop

@[expose] public section

/-! The image runs of `test/Test/Machine/Checks.lean`: corollaries of the final theorems. -/

namespace RV.Checks

theorem image_runs : ImageRuns :=
  runs_of program_correct.2.1 (fits_plain.trans (by decide)) run_facts deep_roots

theorem image_mop_runs : ImageMopRuns :=
  runs_of program_correct_mop.2.1 (fits_mop.trans (by decide)) run_facts deep_roots

end RV.Checks
