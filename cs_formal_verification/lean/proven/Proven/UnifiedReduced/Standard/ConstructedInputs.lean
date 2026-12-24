module
public import Human.Trace.UnifiedReduced.BabyBearNativeTrace
public import Proven.UnifiedReduced.Standard.Execution

@[expose] public section
namespace Airbender.UnifiedReduced.Standard
open Trace Compiler
set_option warningAsError true

/-- The constructive BabyBear target is exactly an instance of the common
    native soundness interface, with every original native premise retained. -/
theorem evidence_of_constructed_inputs {E : Type} [CommRing E] {challenges : NativeMemory.Challenges E}
    {trace : UnifiedTrace babyBearModulus} {initial : RV.State} {cells : List Cell}
    (evidence : BabyBear.NativeTraceInputs challenges trace initial cells) : NativeEvidence .babyBear trace initial cells := by
  cases evidence with
  | mk boot instructions stream setup arguments =>
    exact NativeEvidence.babyBear boot instructions stream setup arguments

theorem execution_of_constructed_inputs {E : Type} [CommRing E] {challenges : NativeMemory.Challenges E}
    {trace : UnifiedTrace babyBearModulus} {initial : RV.State} {cells : List Cell}
    (evidence : BabyBear.NativeTraceInputs challenges trace initial cells) :
    ∃ n, RealizesRun trace initial cells (consumed .babyBear trace) (RV.runAt RV.ROM_END n initial) :=
  native_execution (evidence_of_constructed_inputs evidence)

end Airbender.UnifiedReduced.Standard
