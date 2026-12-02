module
public import Proven.Trace.Construction.RegisterRow

@[expose] public section
namespace Airbender.Trace.Construction.RegisterRow
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def initialImage (before : RV.State) : TimedMemory.Image := fun cell =>
  (0, match cell with | .register r => before.getReg r | .ram _ => 0)

theorem initial_consistent (before : RV.State) :
    ∀ r, (initialImage before (.register r)).2 = before.getReg r := fun _ => rfl

theorem initial_before (before : RV.State) : TimedMemory.Before (initialImage before) 4 := by
  intro cell
  exact Nat.zero_lt_succ _

theorem initial_seeds (before : RV.State) :
    Witness.registerCells.map (token (TimedMemory.nativeImage (p := proth120Modulus) (initialImage before))) =
      Witness.registerSeeds before := by
  simp only [Witness.registerCells, Witness.registerSeeds, List.map_map]
  apply List.map_congr_left
  intro index _
  simp [token, TimedMemory.nativeImage, initialImage, Cell.initialToken, Clock.encode]

theorem initial_image (before : RV.State) :
    initialImageRV (p := proth120Modulus) before Witness.registerCells =
      some (Witness.registerCells.map (token (TimedMemory.nativeImage (initialImage before)))) := by
  rw [initial_seeds]
  exact Witness.registerSeeds_image before

theorem initial_bounds (before : RV.State) : ∀ cell ∈ Witness.registerCells,
    (timeOfPair (Clock.encode (p := proth120Modulus) (initialImage before cell).1)).Bounded := by
  intro cell _
  change (timeOfPair (Clock.encode (p := proth120Modulus) 0)).Bounded
  exact Clock.encode_bounded 0 (by decide)

theorem token_word (image : TimedMemory.Image) (cell : Cell) :
    (token (TimedMemory.nativeImage (p := proth120Modulus) image) cell).word.toBitVec = (image cell).2 := by
  simpa only [token, TimedMemory.nativeImage, MemoryToken.word, Nat.unpair_pair] using
    Arithmetic.Word.ofBitVec_roundtrip (image cell).2

end Airbender.Trace.Construction.RegisterRow
