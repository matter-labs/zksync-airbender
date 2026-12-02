module
public import Proven.UnifiedReduced.Standard.Construction.Shift.PooledModel
public import Proven.UnifiedReduced.Standard.Construction.Shift.Tables
public import Proven.UnifiedReduced.Standard.Construction.Rotate.Pooled

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.Shift
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def tagIndex (mode : Mode) : Fin 8 := ⟨mode.tag, by cases mode <;> decide⟩
def amountIndex (mode : Mode) (args : Arguments) : Fin 32 := ⟨amount mode args, amount_bound mode args⟩

theorem tuple_parts (mode : Mode) (args : Arguments) (i : Fin 4) :
    tuple i (Binary.byte args.first i) (amountIndex mode args) (tagIndex mode) =
      (#v[i.val,(Binary.byte args.first i).toNat,amount mode args,mode.tag,
        part mode args i 0,part mode args i 1,part mode args i 2,part mode args i 3,0,9] : Vector Nat 10) := by
  have bytes (j : Fin 4) : part mode args i j = (contribution mode args i).toNat / 256^j.val % 256 :=
    Rotate.byte_nat _ j
  simp only [tuple, bytes 0, bytes 1, bytes 2, bytes 3]
  norm_num [amountIndex, tagIndex, contribution]

theorem target_member (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (args : Arguments) (i : Fin 5) :
    (Bytes.tableFor profile rom).Contains #[] (target profile mode args i) := by
  by_cases zero : i.val = 0
  · obtain ⟨index, equality⟩ := helper_row (Binary.byte (readSecond mode args) 0) (Binary.byte (readSecond mode args) 1)
    have same : target profile mode args i =
        (Setup.fixedRow index).map (fun n : Nat => (n : ZMod profile.modulus)) := by
      simpa [target, zero, helperTuple, helper] using
        congrArg (Vector.map (fun n : Nat => (n : ZMod profile.modulus))) equality
    rw [same]
    exact Bytes.fixed_member profile rom index
  · let j : Fin 4 := ⟨i.val - 1, by have bound := i.isLt; omega⟩
    obtain ⟨index, equality⟩ := fixed_row j (Binary.byte args.first j) (amountIndex mode args) (tagIndex mode)
    have exactTuple := (tuple_parts mode args j).symm.trans equality
    have same : target profile mode args i =
        (Setup.fixedRow index).map (fun n : Nat => (n : ZMod profile.modulus)) := by
      simpa [target, zero, j] using congrArg (Vector.map (fun n : Nat => (n : ZMod profile.modulus))) exactTuple
    rw [same]
    exact Bytes.fixed_member profile rom index

theorem pooled (profile : Profile) (rom : Nat → BitVec 32) (mode : Mode) (s : Modular.FrameConstruction.Parameters)
    (args : Arguments) (i : Fin 5) :
    (Modular.FrameConstruction.pooledLookup profile rom i).Contains
      (Verification.environment (assignment profile mode s args)) := by
  have same := query profile rom mode s args i
  have member := target_member profile rom mode args i
  rw [← Vector.toList_map] at same
  unfold Lookup.Contains
  cases profile <;> fin_cases i
  all_goals have vectorEq := Vector.toList_inj.mp same
  all_goals rw [vectorEq]
  all_goals exact member

end Airbender.UnifiedReduced.Standard.Construction.Shift
