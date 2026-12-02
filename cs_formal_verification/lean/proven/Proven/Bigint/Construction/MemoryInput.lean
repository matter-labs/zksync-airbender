module
public import Proven.Bigint.Construction.MemoryAddresses

@[expose] public section
namespace Airbender.Bigint.Construction.MemoryFrame
open Arithmetic Trace Trace.Construction
open NonVacuous.Blake2GSpan (ramCell)
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def config (image : TimedMemory.Image) (operation : Operation) (carry : Bool) : Arguments where
  operation := operation
  carry := carry
  destination := (image (.register (10#5))).2
  sourcePointer := (image (.register (11#5))).2
  left := fun _ => 0
  right := fun _ => 0
  previous := fun _ => 0
  time := 0

def limb (bits : BitVec 32) (i : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (if i%2 = 0 then (Word.ofBitVec bits).lo else (Word.ofBitVec bits).hi)

def input (image : TimedMemory.Image) (time : Nat) (operation : Operation) (carry : Bool) : Arguments :=
  {config image operation carry with
    left := fun i => limb (image (ramCell (Word.ofBitVec (image (.register (10#5))).2) (i.val/2))).2 i.val
    right := fun i => limb (image (ramCell (Word.ofBitVec (image (.register (11#5))).2) (i.val/2))).2 i.val
    previous := fun i => (image (locations (config image operation carry) i)).1
    time := time }

theorem input_locations (image : TimedMemory.Image) (time : Nat) (operation : Operation) (carry : Bool) :
    locations (input image time operation carry) = locations (config image operation carry) := rfl

theorem input_values (image : TimedMemory.Image) (time : Nat) (operation : Operation) (carry : Bool)
    (control : Word.ofBitVec (image (.register (12#5))).2 = ⟨control operation carry,0⟩) (i : Fin 19) :
    values (input image time operation carry) i = Word.ofBitVec (image (locations (input image time operation carry) i)).2 := by
  fin_cases i
  all_goals try first | rfl | exact control.symm
  all_goals apply Blake2G.Construction.MemoryFrame.word_ext
  all_goals dsimp [values,input,config,locations,left,right,limb,Word.ofBitVec,limbBase,BitVec.toNat_ofNat]
  all_goals simp only [BitVec.toNat_ofNat,Nat.mod_mod]
  all_goals omega

theorem input_valid (image : TimedMemory.Image) (time : Nat) (operation : Operation) (carry : Bool)
    (destinationAligned : (image (.register (10#5))).2.toNat%32 = 0)
    (sourceAligned : (image (.register (11#5))).2.toNat%32 = 0)
    (aligned : time%4 = 1) (fits : time+2 < 524288*524288)
    (previous : TimedMemory.Before image time) : Valid (input image time operation carry) := by
  exact ⟨destinationAligned,sourceAligned,aligned,fits,fun i => by
    have earlier := previous (locations (config image operation carry) i)
    change (image (locations (config image operation carry) i)).1 < time+2
    omega⟩

end Airbender.Bigint.Construction.MemoryFrame
