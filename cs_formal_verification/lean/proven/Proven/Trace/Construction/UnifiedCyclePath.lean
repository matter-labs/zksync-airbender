module
public import Proven.Trace.Construction.UnifiedCycleMemory

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedCycle
open Arithmetic Compiler UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

inductive Path (cells : List Cell) : RV.State → TimedMemory.Image → Nat →
    List (Row babyBearModulus UnifiedFamily) → List WorkerCertificate →
    RV.State → TimedMemory.Image → Nat → Prop where
  | nil (before image time) : Path cells before image time [] [] before image time
  | cons {before image time next rows workers after last finalTime}
      (cert : Certificate cells before next image time)
      (stepped : RV.stepAt RV.ROM_END before = some next) (aligned : time%4 = 0)
      (tail : Path cells next cert.nextImage (time+4) rows workers after last finalTime) :
      Path cells before image time (cert.row::rows) (cert.workers++workers) after last finalTime

theorem Path.length {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) : finalTime = time+4*rows.length := by
  induction path with
  | nil => simp
  | cons cert stepped aligned tail ih => simp only [List.length_cons]; omega

theorem Path.rom {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) : after.rom = before.rom := by
  induction path with
  | nil => rfl
  | cons cert stepped aligned tail ih => exact ih.trans cert.rom

theorem Path.states {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) :
    (PCState.boundary before.pc (Clock.encode time)::rows.map Row.finish).Perm
      (PCState.boundary after.pc (Clock.encode finalTime)::rows.map Row.start) := by
  induction path with
  | nil => exact List.Perm.refl _
  | cons cert stepped aligned tail ih =>
    simp only [List.map_cons,cert.start,cert.finish]
    exact (ih.cons _).trans (List.Perm.swap _ _ _)

theorem Path.active {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) : ∀ row ∈ rows, row.assignment 4 = 1 := by
  induction path with
  | nil => intro row member; cases member
  | cons cert stepped aligned tail ih =>
    intro row member
    rcases List.mem_cons.mp member with same | member
    · subst row; exact cert.active
    · exact ih row member

theorem Path.split_rows {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) : workers.filterMap (·.splitRow) = [] := by
  induction path with
  | nil => rfl
  | cons cert stepped aligned tail ih => rw [List.filterMap_append,cert.split_rows,ih]; rfl

theorem Path.requests {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime) :
    rows.flatMap calls = (workers.filterMap (·.standardRow)).map Delegation.Requests.fulfillment := by
  induction path with
  | nil => rfl
  | cons cert stepped aligned tail ih =>
    simp only [List.flatMap_cons,List.filterMap_append,List.map_append,cert.worker_rows,cert.requests aligned,ih]

/-- All CPU and worker transfers share the one constructed architectural image. -/
theorem Path.memory {cells before image time rows workers after last finalTime}
    (path : Path cells before image time rows workers after last finalTime)
    (distinct : cells.Nodup) (registerZero : Cell.register 0 ∈ cells) :
    let steps := rows.flatMap cpuSteps ++ (workers.filterMap (·.standardRow)).flatMap Delegation.Row.memorySteps
    (cells.map (token (TimedMemory.nativeImage image)) ++ steps.map Prod.snd).Perm
      (cells.map (token (TimedMemory.nativeImage last)) ++ steps.map Prod.fst) := by
  induction path with
  | nil => exact List.Perm.refl _
  | cons cert stepped aligned tail ih =>
    have one := cert.memory distinct registerZero aligned
    rw [List.perm_iff_count] at one ih ⊢
    intro value
    have first := one value
    have later := ih value
    simp only [List.flatMap_cons,List.filterMap_append,cert.worker_rows,List.flatMap_append,
      List.map_append,List.count_append] at first later ⊢
    omega

end Airbender.Trace.Construction.UnifiedCycle
