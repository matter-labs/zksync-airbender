module
public import Proven.Trace.Construction.CellRowMemory
public import Proven.Trace.Construction.CellRowPublic

@[expose] public section
namespace Airbender.Trace.Construction.CellRow
open UnifiedReduced
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Internal assembly of certificates produced along actual architectural steps. -/
inductive Path (cells : List Cell) : RV.State → TimedMemory.Image → Nat → List (Row proth120Modulus Proth120.Kind) →
    RV.State → TimedMemory.Image → Nat → Prop where
  | nil (before image time) : Path cells before image time [] before image time
  | cons {before image time next rows after last finalTime}
      (cert : Certificate cells before image time)
      (stepped : Proth120.step before = some next)
      (pc : next.pc = cert.target) (rom : next.rom = before.rom)
      (input : next.input = before.input.drop (Proth120.isRead cert.row).toNat)
      (aligned : time % 4 = 0)
      (tail : Path cells next cert.nextImage (time + 4) rows after last finalTime) :
      Path cells before image time (cert.row :: rows) after last finalTime

theorem Path.length {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) : finalTime = time + 4 * rows.length := by
  induction path with
  | nil => simp
  | cons cert stepped pc rom input aligned tail ih => simp only [List.length_cons]; omega

theorem Path.rom {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) : after.rom = before.rom := by
  induction path with
  | nil => rfl
  | cons cert stepped pc rom input aligned tail ih => exact ih.trans rom

/-- The PC permutation follows from the actual execution order and exact native
    start/finish columns. No state permutation is assumed. -/
theorem Path.states {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) :
    (PCState.boundary before.pc (Clock.encode time) :: rows.map Row.finish).Perm
      (PCState.boundary after.pc (Clock.encode finalTime) :: rows.map Row.start) := by
  induction path with
  | nil => exact List.Perm.refl _
  | @cons before image time next rows after last finalTime cert stepped pc rom input aligned tail ih =>
    have start : cert.row.start = PCState.boundary before.pc (Clock.encode time) := cert.start
    have finish : cert.row.finish = PCState.boundary cert.target (Clock.encode (time + 4)) := cert.finish
    simp only [List.map_cons, start, finish]
    rw [← pc]
    exact (ih.cons _).trans (List.Perm.swap _ _ _)

/-- The RAM permutation follows by composing the concrete cell updates of every
    row. All three ports are included, including aliased read refreshes. -/
theorem Path.memory {cells before image time rows after last finalTime}
    (path : Path cells before image time rows after last finalTime) (distinct : cells.Nodup) :
    (cells.map (token (TimedMemory.nativeImage image)) ++ rows.flatMap Row.writes).Perm
      (cells.map (token (TimedMemory.nativeImage last)) ++ rows.flatMap Row.reads) := by
  induction path with
  | nil => exact List.Perm.refl _
  | cons cert stepped pc rom input aligned tail ih =>
    have one := cert.memory distinct aligned
    rw [List.perm_iff_count] at one ih ⊢
    intro value
    have first := one value
    have later := ih value
    simp only [List.flatMap_cons, List.count_append] at first later ⊢
    omega

end Airbender.Trace.Construction.CellRow
