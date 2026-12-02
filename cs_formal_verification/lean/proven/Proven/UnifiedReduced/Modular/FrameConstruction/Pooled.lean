module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Transport
public import Proven.UnifiedReduced.Modular.FrameConstruction.PooledCertificate

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
open AddSub.Modular
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem pooled_same (profile : Standard.Profile) (rom : Nat → BitVec 32) (i : Fin 5)
    (op : Opcode) (a b old : BitVec 32) (frame : Frame (ZMod profile.modulus)) :
    (pooledLookup profile rom i).entry.map
        (Expression.eval (Verification.environment (frame.apply (Construction.assignment op a b old)))) =
      (pooledLookup profile rom i).entry.map
        (Expression.eval (Verification.environment (Construction.assignment op a b old))) := by
  have checked := List.all_eq_true.mp (pooled_checked profile rom op) i (List.mem_finRange i)
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_map]
  have listBound : j < (pooledLookup profile rom i).entry.toList.length := by
    simpa only [Vector.length_toList] using hj
  have member : (pooledLookup profile rom i).entry[j] ∈ (pooledLookup profile rom i).entry.toList := by
    simpa only [List.get_eq_getElem, Vector.getElem_toList] using
      List.get_mem (pooledLookup profile rom i).entry.toList ⟨j, listBound⟩
  obtain ⟨scope, identity⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ member)
  exact transport op a b old frame _
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp scope k hk)) identity

/-- The five pooled lookups keep their already constructed public rows at arbitrary frames. -/
theorem pooled (profile : Standard.Profile) (rom : Nat → BitVec 32) (i : Fin 5)
    (op : Opcode) (a b old : BitVec 32) (frame : Frame (ZMod profile.modulus)) :
    (pooledLookup profile rom i).Contains
      (Verification.environment (frame.apply (Construction.assignment op a b old))) := by
  unfold Lookup.Contains
  rw [pooled_same]
  have source := Construction.source_holds profile op a b old rom
  have core := Verification.holds_of_sublist source (List.sublist_append_left _ _)
  have lookups := (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp core).2
  apply lookups
  cases profile <;> exact List.get_mem _ _

end Airbender.UnifiedReduced.Modular.FrameConstruction
