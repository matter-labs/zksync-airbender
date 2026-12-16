module
public import Proven.Trace.Construction.FieldRowMemory

@[expose] public section
namespace Airbender.Trace.Construction.FieldRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Constructed source frames along the actual architectural execution. -/
inductive Path (profile : Standard.Profile) (cells : List Cell) :
    RV.State → TimedMemory.Image → Nat → List (Row profile.modulus UnifiedFamily) →
    RV.State → TimedMemory.Image → Nat → Prop where
  | nil (before image time) : Path profile cells before image time [] before image time
  | cons {before image time next rows after last finalTime}
      (cert : Certificate profile cells before next image time)
      (stepped : RV.stepAt (profile.romLimbs * 65536) before = some next)
      (aligned : time % 4 = 0)
      (tail : Path profile cells next cert.nextImage (time + 4) rows after last finalTime) :
      Path profile cells before image time (cert.row :: rows) after last finalTime

theorem Path.length {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) : finalTime = time + 4 * rows.length := by
  induction path with
  | nil => simp
  | cons cert stepped aligned tail ih => simp only [List.length_cons]; omega

theorem Path.rom {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) : after.rom = before.rom := by
  induction path with
  | nil => rfl
  | cons cert stepped aligned tail ih => exact ih.trans cert.rom

/-- The exact source frame boundaries construct the complete state permutation. -/
theorem Path.states {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) :
    (PCState.boundary before.pc (Clock.encode time) :: rows.map Row.finish).Perm
      (PCState.boundary after.pc (Clock.encode finalTime) :: rows.map Row.start) := by
  induction path with
  | nil => exact List.Perm.refl _
  | cons cert stepped aligned tail ih =>
    have start : cert.row.start = PCState.boundary _ (Clock.encode _) := cert.start
    simp only [List.map_cons,start,cert.finish_after]
    exact (ih.cons _).trans (List.Perm.swap _ _ _)

/-- The scheduled cell updates construct the full native RAM permutation. -/
theorem Path.memory {profile cells before image time rows after last finalTime}
    (path : Path profile cells before image time rows after last finalTime) (distinct : cells.Nodup) :
    (cells.map (token (TimedMemory.nativeImage image)) ++ rows.flatMap Row.writes).Perm
      (cells.map (token (TimedMemory.nativeImage last)) ++ rows.flatMap Row.reads) := by
  induction path with
  | nil => exact List.Perm.refl _
  | cons cert stepped aligned tail ih =>
    have one := cert.memory distinct aligned
    rw [List.perm_iff_count] at one ih ⊢
    intro value
    have first := one value
    have later := ih value
    simp only [List.flatMap_cons,List.count_append] at first later ⊢
    omega

end Airbender.Trace.Construction.FieldRow
