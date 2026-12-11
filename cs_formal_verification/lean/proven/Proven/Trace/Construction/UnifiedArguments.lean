module
public import Proven.Trace.Construction.UnifiedBoot
public import Proven.Trace.Construction.UnifiedProgram
public import Proven.Trace.Construction.FieldPathStream
public import Proven.Compiler.PermutationArguments

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedBoundary
open InitsTeardowns Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

noncomputable def workers : Machine.WorkerPools babyBearModulus where
  standard := ⟨Delegation.modeledSetup Keccak.Controller.rows,[],[],[]⟩
  split := ⟨[],[],[]⟩

theorem worker_rows : WorkerRowsCertified workers := ⟨[],rfl,rfl⟩

theorem padded_worker_rows : PaddedWorkerRowsCertified workers := by
  refine ⟨[],?_,rfl,rfl⟩
  intro cert member
  cases member

theorem path_active {profile cells before after image time rows last finalTime}
    (path : FieldRow.Path profile cells before image time rows after last finalTime) :
    ∀ row ∈ rows, row.assignment row.columns.execute = 1 := by
  induction path with
  | nil => intro row member; cases member
  | cons cert stepped aligned tail ih =>
    intro row member
    rcases List.mem_cons.mp member with same | member
    · subst row; exact cert.active
    · exact ih row member

theorem active_trace {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)}
    (path : FieldRow.Path .babyBear cells initial (CellInitial.initialImage initial) 4 rows after last finalTime) :
    PaddingBoundary.active (trace initial after last finalTime rows) = trace initial after last finalTime rows := by
  have selected : rows.filter (fun row => decide (row.assignment row.columns.execute = 1)) = rows := by
    apply List.filter_eq_self.mpr
    intro row member
    exact decide_eq_true (path_active path row member)
  unfold PaddingBoundary.active
  change ({trace initial after last finalTime rows with rows := rows.filter (fun row => decide (row.assignment row.columns.execute = 1))} : UnifiedTrace babyBearModulus) = _
  rw [selected]
  rfl

theorem not_caller {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)}
    (path : FieldRow.Path .babyBear cells initial (CellInitial.initialImage initial) 4 rows after last finalTime)
    (row : Row babyBearModulus UnifiedFamily) (member : row ∈ rows) : ¬ Caller.Selected row.assignment := by
  change row.assignment 18 ≠ 1
  rw [path.noRequest row member]
  decide +kernel

theorem architectural_steps {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)}
    (path : FieldRow.Path .babyBear cells initial (CellInitial.initialImage initial) 4 rows after last finalTime) :
    Machine.unifiedSteps (trace initial after last finalTime rows) = rows.flatMap Row.memorySteps := by
  apply InitsTeardowns.Proofs.flatMap_congr_mem
  intro row member
  rw [Caller.machinePorts,ite_eq_right (not_caller path row member)]
  rfl

/-- Construct the state, request and full architectural RAM permutations; no
    matching or native-acceptance premise is supplied by the architectural domain. -/
theorem arguments {tables : ProgramLookupRows} {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)} (reset : Reset initial)
    (path : FieldRow.Path .babyBear cells initial (CellInitial.initialImage initial) 4 rows after last finalTime)
    (certified : List (UnifiedLogicalRowCertificate tables))
    (same : certified.map (fun cert => cert.row) = rows) :
    UnifiedNativeArguments tables certified (trace initial after last finalTime rows) workers := by
  refine ⟨worker_rows,same.symm,?_,?_,?_⟩
  · have states := path.states
    rw [reset.pc] at states
    exact states
  · have empty : rows.filter (fun row => decide (Caller.Selected row.assignment)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row member
      simpa only [decide_eq_true_eq] using not_caller path row member
    change Delegation.Requests.Matching ((rows.filter _).map _) []
    rw [empty]
    exact List.Perm.refl _
  · have writes : (Machine.unifiedSteps (trace initial after last finalTime rows)).map Prod.snd =
        rows.flatMap Row.writes := by
      rw [architectural_steps path,List.map_flatMap]
      simp only [memory_steps_writes]
    have reads : (Machine.unifiedSteps (trace initial after last finalTime rows)).map Prod.fst =
        rows.flatMap Row.reads := by
      rw [architectural_steps path,List.map_flatMap]
      simp only [memory_steps_reads]
    have memory := path.memory cells_distinct
    rw [initial_tokens reset] at memory
    rw [show workers.steps = [] from rfl,List.append_nil,writes,reads]
    exact memory


end Airbender.Trace.Construction.UnifiedBoundary
