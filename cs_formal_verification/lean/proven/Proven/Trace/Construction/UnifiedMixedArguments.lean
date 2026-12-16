module
public import Proven.Trace.Construction.UnifiedBoot
public import Proven.Trace.Construction.UnifiedCycleProgram
public import Proven.Trace.Construction.UnifiedCyclePathStream
public import Proven.Compiler.PermutationArguments

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedMixedBoundary
open Arithmetic Compiler UnifiedReduced UnifiedBoundary UnifiedCycle
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

noncomputable def workerPools (certificates : List WorkerCertificate) : Machine.WorkerPools babyBearModulus where
  standard := ⟨Delegation.modeledSetup Keccak.Controller.rows,certificates.filterMap (·.standardRow),[],[]⟩
  split := ⟨[],[],[]⟩

theorem worker_rows {before image time rows workers after last finalTime}
    (path : UnifiedCycle.Path cells before image time rows workers after last finalTime) :
    WorkerRowsCertified (workerPools workers) := ⟨workers,rfl,path.split_rows.symm⟩

theorem padded_worker_rows {before image time rows workers after last finalTime}
    (path : UnifiedCycle.Path cells before image time rows workers after last finalTime) :
    PaddedWorkerRowsCertified (workerPools workers) := by
  refine ⟨workers.map (·.toWorkerRowCertificate),?_,?_,?_⟩
  · intro cert member
    obtain ⟨original,_,rfl⟩ := List.mem_map.mp member
    exact Or.inr original.active
  · simp only [List.filterMap_map]
    rfl
  · simpa only [workerPools,List.filterMap_map,Function.comp_def] using path.split_rows.symm

theorem standard_active (cert : WorkerCertificate) (row : Delegation.Row babyBearModulus)
    (same : cert.standardRow = some row) : row.assignment row.columns.execute = 1 := by
  cases family : cert.family <;> simp only [WorkerRowCertificate.standardRow,family] at same
  all_goals first
    | (obtain rfl := Option.some.inj same
       simpa only [workerColumns,family,Delegation.Row.columns] using cert.active)
    | cases same

theorem active_workers (certificates : List WorkerCertificate) : Machine.activeWorkers (workerPools certificates) = workerPools certificates := by
  have selected : (certificates.filterMap (·.standardRow)).filter (fun row => decide (row.assignment row.columns.execute = 1)) =
      certificates.filterMap (·.standardRow) := by
    apply List.filter_eq_self.mpr
    intro row member
    obtain ⟨cert,_,same⟩ := List.mem_filterMap.mp member
    exact decide_eq_true (standard_active cert row same)
  unfold Machine.activeWorkers workerPools
  rw [selected]
  rfl

theorem active_trace {before image time rows workers after last finalTime}
    (path : UnifiedCycle.Path cells before image time rows workers after last finalTime) (initial : RV.State) :
    PaddingBoundary.active (trace initial after last finalTime rows) = trace initial after last finalTime rows := by
  have participating : ∀ row ∈ rows, row.assignment row.columns.execute = 1 := by
    induction path with
    | nil => intro row member; cases member
    | cons cert stepped aligned tail ih =>
      intro row member
      rcases List.mem_cons.mp member with same | member
      · subst row
        have column : cert.row.columns.execute = 4 := by cases cert <;> rfl
        rw [column]
        exact cert.active
      · exact ih row member
  have selected : rows.filter (fun row => decide (row.assignment row.columns.execute = 1)) = rows := by
    apply List.filter_eq_self.mpr
    intro row member
    exact decide_eq_true (participating row member)
  unfold PaddingBoundary.active
  change ({trace initial after last finalTime rows with rows := rows.filter _} : UnifiedTrace babyBearModulus) = _
  rw [selected]
  rfl

theorem calls_filter (rows : List (Row babyBearModulus UnifiedFamily)) :
    rows.flatMap UnifiedCycle.calls = (rows.filter (fun row => decide (Caller.Selected row.assignment))).map (fun row => Caller.request row.assignment) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    by_cases selected : Caller.Selected row.assignment
    all_goals simp [UnifiedCycle.calls,selected,ih]

theorem arguments {tables : ProgramLookupRows} {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)} {workers : List WorkerCertificate} (reset : Reset initial)
    (path : UnifiedCycle.Path cells initial (CellInitial.initialImage initial) 4 rows workers after last finalTime)
    (certified : List (UnifiedLogicalRowCertificate tables)) (same : certified.map (fun cert => cert.row) = rows) :
    UnifiedNativeArguments tables certified (trace initial after last finalTime rows) (workerPools workers) := by
  refine ⟨worker_rows path,same.symm,?_,?_,?_⟩
  · have states := path.states
    rw [reset.pc] at states
    exact states
  · change Delegation.Requests.Matching ((rows.filter _).map _) ((workers.filterMap (fun cert : WorkerCertificate => cert.standardRow)).map _ ++ [])
    rw [List.append_nil,←calls_filter,path.requests]
    exact List.perm_append_comm
  · have matched := path.memory cells_distinct (register_mem 0)
    rw [initial_tokens reset] at matched
    have cpu : Machine.unifiedSteps (trace initial after last finalTime rows) = rows.flatMap cpuSteps := rfl
    have worker : (workerPools workers).steps =
        (workers.filterMap (fun cert : WorkerCertificate => cert.standardRow)).flatMap Delegation.Row.memorySteps ++ [] := rfl
    rw [cpu,worker,List.append_nil]
    exact matched


end Airbender.Trace.Construction.UnifiedMixedBoundary
