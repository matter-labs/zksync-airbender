module
public import Proven.UnifiedReduced.Standard.Construction.Memory.Natural
public import Proven.UnifiedReduced.Standard.Construction.Bytes.Tables

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Memory
set_option warningAsError true
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false

def romRow (rom : Nat → BitVec 32) (key : Nat) : Vector Nat 10 :=
  let word := Airbender.Arithmetic.Word.ofBitVec (rom key)
  #v[4 * key, word.lo, word.hi, 0,0,0,0,0,0,34]

theorem select_rom (rom : Nat → BitVec 32) (key : Fin 1048576) :
    Setup.rowWith rom ⟨key.val + 1048961, by have h := key.isLt; omega⟩ = romRow rom key.val := by
  dsimp only [Setup.rowWith]
  rw [dite_eq_right (by omega)]
  change romRow rom ((key.val + 1048961) - 1048961) = romRow rom key.val
  exact congrArg (romRow rom) (Nat.add_sub_cancel_right key.val 1048961)

theorem rom_member (profile : Profile) (rom : Nat → BitVec 32) (key : Nat)
    (bound : key < profile.romLimbs * 16384) :
    (Bytes.tableFor profile rom).Contains #[] ((romRow rom key).map (fun n : Nat => (n : ZMod profile.modulus))) := by
  cases profile
  · refine ⟨(⟨key + 1048961, by change key < 64 * 16384 at bound; omega⟩ : Fin 2097537), ?_⟩
    dsimp only
    rw [select_rom rom ⟨key, by change key < 64 * 16384 at bound; omega⟩]
  · refine ⟨(⟨key + 1048961, by change key < 8 * 16384 at bound; omega⟩ : Fin 1180033), ?_⟩
    dsimp only
    rw [select_rom rom ⟨key, by change key < 8 * 16384 at bound; omega⟩]

end Airbender.UnifiedReduced.Standard.Construction.Memory
