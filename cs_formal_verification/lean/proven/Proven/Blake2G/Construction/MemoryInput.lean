module
public import Proven.Blake2G.Construction.MemoryAddresses

@[expose] public section
namespace Airbender.Blake2G.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- Only the architectural control and pointer registers determine the footprint. -/
def config (image : TimedMemory.Image) : RowInput where
  control := (image (.register 12)).2.toNat
  statePointer := Word.ofBitVec (image (.register 10)).2
  messagePointer := Word.ofBitVec (image (.register 11)).2
  a := ⟨0,0⟩
  b := ⟨0,0⟩
  c := ⟨0,0⟩
  d := ⟨0,0⟩
  mx := ⟨0,0⟩
  my := ⟨0,0⟩
  previous := fun _ => 0
  invocation := 0

def input (image : TimedMemory.Image) (time : Nat) : RowInput :=
  {config image with
    a := Word.ofBitVec (image (locations (config image) 1)).2
    b := Word.ofBitVec (image (locations (config image) 2)).2
    c := Word.ofBitVec (image (locations (config image) 3)).2
    d := Word.ofBitVec (image (locations (config image) 4)).2
    mx := Word.ofBitVec (image (locations (config image) 6)).2
    my := Word.ofBitVec (image (locations (config image) 7)).2
    previous := fun i => (image (locations (config image) i)).1
    invocation := time }

theorem input_locations (image : TimedMemory.Image) (time : Nat) :
    locations (input image time) = locations (config image) := rfl

theorem input_values (image : TimedMemory.Image) (time : Nat)
    (control : (image (.register 12)).2.toNat < 256) (i : Fin 9) :
    values (input image time) i = Word.ofBitVec (image (locations (input image time) i)).2 := by
  change (image (.register (12#5))).2.toNat < 256 at control
  fin_cases i
  all_goals first | rfl | (apply word_ext <;> dsimp [values,input,locations,config,Word.ofBitVec,limbBase] <;> omega)

theorem input_valid (image : TimedMemory.Image) (time : Nat)
    (control : (image (.register 12)).2.toNat < 256)
    (stateAligned : (image (.register 10)).2.toNat%64 = 0)
    (messageAligned : (image (.register 11)).2.toNat%64 = 0)
    (aligned : time%4 = 1) (fits : time+2 < 524288*524288)
    (previous : TimedMemory.Before image time) : Valid (input image time) := by
  refine ⟨?_,aligned,fits,?_⟩
  · constructor
    · exact control
    · refine ⟨Word.ofBitVec_bound _,?_⟩
      change (image (.register 10)).2.toNat%65536%64 = 0
      omega
    · refine ⟨Word.ofBitVec_bound _,?_⟩
      change (image (.register 11)).2.toNat%65536%64 = 0
      omega
    · exact Word.ofBitVec_bound _
    · exact Word.ofBitVec_bound _
    · exact Word.ofBitVec_bound _
    · exact Word.ofBitVec_bound _
    · exact Word.ofBitVec_bound _
    · exact Word.ofBitVec_bound _
    · intro i; exact Nat.zero_lt_succ _
    · rfl
    · change 1+2 < 524288; decide
  · intro i
    have earlier := previous (locations (config image) i)
    change (image (locations (config image) i)).1 < time+2
    omega

end Airbender.Blake2G.Construction.MemoryFrame
