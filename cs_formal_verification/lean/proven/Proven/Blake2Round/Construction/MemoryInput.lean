module
public import Proven.Blake2Round.Construction.MemoryAddresses

@[expose] public section
namespace Airbender.Blake2Round.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
open NonVacuous.Blake2GSpan (ramCell)
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def config (image : TimedMemory.Image) (round : Fin 10) (flags : Fin 8) : RowInput where
  round := round
  flags := flags
  statePointer := Word.ofBitVec (image (.register 10)).2
  messagePointer := Word.ofBitVec (image (.register 11)).2
  state := fun _ => ⟨0,0⟩
  extended := fun _ => ⟨0,0⟩
  message := fun _ => ⟨0,0⟩
  previous := fun _ => 0
  invocation := 0

def input (image : TimedMemory.Image) (time : Nat) (round : Fin 10) (flags : Fin 8) : RowInput :=
  {config image round flags with
    state := fun i => Word.ofBitVec (image (ramCell (config image round flags).statePointer i)).2
    extended := fun i => Word.ofBitVec (image (ramCell (config image round flags).statePointer (i+8))).2
    message := fun i => Word.ofBitVec (image (ramCell (config image round flags).messagePointer i)).2
    previous := fun i => (image (locations (config image round flags) (Fin.ofNat 43 i))).1
    invocation := time }

theorem input_locations (image : TimedMemory.Image) (time : Nat) (round : Fin 10) (flags : Fin 8) :
    locations (input image time round flags) = locations (config image round flags) := rfl

theorem input_previous (image : TimedMemory.Image) (time : Nat) (round : Fin 10) (flags : Fin 8) (i : Fin 43) :
    (input image time round flags).previous i.val = (image (locations (config image round flags) i)).1 := by
  have same : Fin.ofNat 43 i.val = i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
  simp only [input,same]

theorem input_values (image : TimedMemory.Image) (time : Nat) (round : Fin 10) (flags : Fin 8)
    (control : Word.ofBitVec (image (.register 12)).2 = ⟨0,flags.val+8*2^round.val⟩) (i : Fin 43) :
    values (input image time round flags) i = Word.ofBitVec (image (locations (input image time round flags) i)).2 := by
  fin_cases i
  all_goals first | rfl | exact control.symm

theorem input_valid (image : TimedMemory.Image) (time : Nat) (round : Fin 10) (flags : Fin 8)
    (stateAligned : (image (.register 10)).2.toNat%128 = 0)
    (messageAligned : (image (.register 11)).2.toNat%64 = 0)
    (aligned : time%4 = 1) (fits : time+2 < 524288*524288)
    (previous : TimedMemory.Before image time) : Valid (input image time round flags) := by
  refine ⟨?_,aligned,fits,?_⟩
  · constructor
    · refine ⟨Word.ofBitVec_bound _,?_⟩
      change (image (.register 10)).2.toNat%65536%128 = 0
      omega
    · refine ⟨Word.ofBitVec_bound _,?_⟩
      change (image (.register 11)).2.toNat%65536%64 = 0
      omega
    · intro i bound; exact Word.ofBitVec_bound _
    · intro i bound; exact Word.ofBitVec_bound _
    · intro i bound; exact Word.ofBitVec_bound _
    · intro i bound; exact Nat.zero_lt_succ _
    · rfl
    · change 1+2 < 524288; decide
  · intro i bound
    have earlier := previous (locations (config image round flags) (Fin.ofNat 43 i))
    change (image (locations (config image round flags) (Fin.ofNat 43 i))).1 < time+2
    omega

end Airbender.Blake2Round.Construction.MemoryFrame
