module
public import Proven.Compiler.StandaloneCompleteness.Image

@[expose] public section
namespace Airbender.InitsTeardowns.Native.Completeness
open Trace Arithmetic Compiler Compiler.NativeArithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

noncomputable def extension {E : Type} [CommRing E] (data : Data) (challenges : NativeMemory.Challenges E)
    (row : Nat) : GKRAddress → E :=
  values challenges (withSetupAddresses importedLayout row (physical data row))

theorem realizes {E : Type} [CommRing E] (data : Data) (admissible : data.Admissible)
    (challenges : NativeMemory.Challenges E)
    (windows : ∀ set : Fin 8, challenges.memory.windows set.val = data.tops[set.val]) :
    Realizes data challenges (witness data) (physical data) (extension data challenges) := by
  have accepted row := native challenges (withSetupAddresses importedLayout row (physical data row))
  have products := Proofs.Standalone.soundness challenges (witness data) (physical data) (extension data challenges)
    windows admissible.2 (fun _ _ => rfl) (fun row _ => (accepted row).1)
  refine ⟨rfl,no_queries,table_sides,?_,token_image data admissible,products⟩
  intro row _
  exact ⟨placement data row,(native challenges (physical data row)).2.2,(accepted row).2.1,(accepted row).1⟩

theorem complete : CompletenessClaim := by
  intro data admissible
  refine ⟨witness data,physical data,?_⟩
  intro E _ challenges windows
  exact ⟨extension data challenges,realizes data admissible challenges windows⟩

/-- Every terminal cell is nonzero at a timestamp beyond the low-limb boundary. -/
def exampleData : Data where
  tops := #v[0,1,2,3,4,5,6,7]
  word _ _ := 1
  time _ _ := 524289

def exampleChallenges : NativeMemory.Challenges F :=
  ⟨⟨RingHom.id _,1,fun _ => 1,fun set => set⟩,1⟩

theorem example_valid : exampleData.Admissible := by
  change (List.range 8).Pairwise (· < ·) ∧ ∀ top ∈ List.range 8, top < 64
  constructor
  · decide +kernel
  · intro top inside
    have := List.mem_range.mp inside
    omega

theorem example_windows : ∀ set : Fin 8,
    exampleChallenges.memory.windows set.val = exampleData.tops[set.val] := by
  intro set
  fin_cases set <;> rfl

theorem nonvacuous : CompletenessSatisfiableClaim := by
  exact ⟨exampleData,example_valid,exampleChallenges,example_windows,rfl,rfl,rfl,
    witness exampleData,physical exampleData,extension exampleData exampleChallenges,
    realizes exampleData example_valid exampleChallenges example_windows⟩

end Airbender.InitsTeardowns.Native.Completeness
