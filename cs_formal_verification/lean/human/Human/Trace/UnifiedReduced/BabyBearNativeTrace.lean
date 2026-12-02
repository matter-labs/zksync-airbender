module
public import Human.Compiler.PermutationTargets

@[expose] public section
namespace Airbender.UnifiedReduced.BabyBear
open Trace Trace.Machine Compiler PaddingBoundary

/-- The complete native submission under the supplied shared challenges. -/
inductive NativeTraceInputs {E : Type} [CommRing E] (challenges : NativeMemory.Challenges E)
    (trace : UnifiedTrace babyBearModulus) (initial : RV.State) (cells : List Cell) : Prop where
  | mk {workers program inits tables certificates values}
      (boot : BootInputs .unified (active trace) initial cells program InitsTeardowns.unifiedLayout inits)
      (instructions : NoSpecial5 program) (stream : UnifiedStreamPorts (active trace) initial.input)
      (setup : NativePublicSetup.Bound initial program tables)
      (arguments : PaddedUnifiedPermutationArguments challenges tables certificates values trace workers) :
      NativeTraceInputs challenges trace initial cells

/-- All submitted base-field rows, physical witnesses and setup data are fixed before
    sampling extension challenges. The worker certificate order is fixed as well. -/
structure NativeTraceCommitment (trace : UnifiedTrace babyBearModulus) (initial : RV.State) (cells : List Cell) where
  workers : Machine.WorkerPools babyBearModulus
  program : List RVMachineProgramEntry
  inits : List (InitsTeardowns.Witness babyBearModulus InitsTeardowns.unifiedLayout)
  tables : ProgramLookupRows
  certificates : List (UnifiedRowCertificate tables)
  workerCertificates : List WorkerRowCertificate
  boot : BootInputs .unified (active trace) initial cells program InitsTeardowns.unifiedLayout inits
  stream : UnifiedStreamPorts (active trace) initial.input
  setup : NativePublicSetup.Bound initial program tables
  rows : trace.rows = certificates.map (·.row)
  selectors : ∀ certificate ∈ certificates,
    certificate.row.assignment certificate.row.columns.execute = 0 ∨
      certificate.row.assignment certificate.row.columns.execute = 1
  workerSelectors : ∀ certificate ∈ workerCertificates,
    certificate.assignment (workerColumns certificate.family).execute = 0 ∨
      certificate.assignment (workerColumns certificate.family).execute = 1
  standardRows : workers.standard.rows = workerCertificates.filterMap (·.standardRow)
  splitRows : workers.split.rows = workerCertificates.filterMap (·.splitRow)
  production : NativeMemory.PaddedRamPermutation trace workers

/-- The existing soundness interface also excludes special5 in its program.
    This separate commitment retains that premise without restricting public text. -/
structure NativeSoundnessCommitment (trace : UnifiedTrace babyBearModulus) (initial : RV.State) (cells : List Cell)
    extends NativeTraceCommitment trace initial cells where
  instructions : NoSpecial5 program

/-- Only extension-field value maps may depend on the shared challenges. -/
def NativeTraceCommitment.Extends {trace initial cells} (main : NativeTraceCommitment trace initial cells)
    {E : Type} [CommRing E] (challenges : NativeMemory.Challenges E) : Prop :=
  ∃ values workerValues, UnifiedExtensions challenges main.certificates values ∧
    List.Forall₂ (fun certificate values =>
      NativeMemory.Holds (NativeWorkerLookups.circuitFor certificate.family) challenges certificate.physical values)
      main.workerCertificates workerValues

end Airbender.UnifiedReduced.BabyBear
