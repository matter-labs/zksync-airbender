module
public import Proven.Trace.Construction.CellUpdate
public import Proven.Trace.Construction.RegisterTokens

@[expose] public section
namespace Airbender.Trace.Construction.CellInitial
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def initialImage (before : RV.State) : TimedMemory.Image := fun cell => (0, (cell.readRV before).getD 0)

theorem readable (before : RV.State) (cell : Cell) (aligned : cell.Aligned) :
    ∃ value, cell.readRV before = some value := by
  cases cell
  · exact ⟨_, rfl⟩
  · exact ⟨_, Proofs.readRV_ram before (Proofs.readable_of_aligned aligned)⟩

theorem consistent (cells : List Cell) (before : RV.State) (aligned : ∀ c ∈ cells, c.Aligned) :
    CellUpdate.Consistent cells before (initialImage before) := by
  intro cell member
  obtain ⟨value, read⟩ := readable before cell (aligned cell member)
  simp only [initialImage, read, Option.getD_some]

theorem before (state : RV.State) : TimedMemory.Before (initialImage state) 4 := by
  intro cell
  exact Nat.zero_lt_succ _

theorem image_of_consistent {p : Nat} (cells : List Cell) (state : RV.State) (image : TimedMemory.Image)
    (actual : CellUpdate.Consistent cells state image) (zero : ∀ c ∈ cells, (image c).1 = 0) :
    initialImageRV (p := p) state cells = some (cells.map (token (TimedMemory.nativeImage image))) := by
  induction cells with
  | nil => rfl
  | cons cell rest ih =>
    have read := actual cell List.mem_cons_self
    have clock := zero cell List.mem_cons_self
    have tail := ih (fun c member => actual c (List.mem_cons_of_mem _ member))
      (fun c member => zero c (List.mem_cons_of_mem _ member))
    simp only [initialImageRV, List.mapM_cons, read, Option.map_some] at tail ⊢
    rw [tail]
    simp [Construction.token, TimedMemory.nativeImage, Cell.initialToken, Clock.encode, clock]

theorem initial_image {p : Nat} (cells : List Cell) (state : RV.State) (aligned : ∀ c ∈ cells, c.Aligned) :
    initialImageRV (p := p) state cells = some (cells.map (token (TimedMemory.nativeImage (initialImage state)))) :=
  image_of_consistent cells state (initialImage state) (consistent cells state aligned) (fun _ _ => rfl)

theorem initial_bounds {p : Nat} [CircuitField p] (state : RV.State) (cells : List Cell) :
    ∀ cell ∈ cells, (timeOfPair (Clock.encode (p := p) (initialImage state cell).1)).Bounded := by
  intro cell _
  exact Clock.encode_bounded 0 (by decide)

end Airbender.Trace.Construction.CellInitial
