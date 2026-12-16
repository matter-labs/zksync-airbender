module
public import Human.Circuits.InitsTeardowns.Native.Standalone
public import Human.Compiler.NativeLookups
public import Human.Compiler.WorkerCompleteness

@[expose] public section
namespace Airbender.InitsTeardowns.Native.Completeness
open Trace Arithmetic Compiler Compiler.NativeArithmetic

/-- The eight public windows and an arbitrary canonical terminal image on
    every one of the standalone circuit's physical rows. Boot RAM is zero. -/
structure Data where
  tops : Vector Nat 8
  word : Fin 8 → Fin 16777216 → BitVec 32
  time : Fin 8 → Fin 16777216 → BitVec 38

def Data.Admissible (data : Data) : Prop := TopBitsChecked data.tops.toList

def cell (data : Data) (set : Fin 8) (row : Fin 16777216) : Cell :=
  .ram (BitVec.ofNat 32 (windowAddress importedLayout data.tops[set.val] row.val))

def terminal (data : Data) (set : Fin 8) (row : Fin 16777216) : MemoryToken babyBearModulus :=
  let word := Word.ofBitVec (data.word set row)
  ⟨(cell data set row).addressCode,WorkerCompleteness.clock (data.time set row).toNat,Nat.pair word.lo word.hi⟩

/-- All native gates, placements, exact absence of lookup requests, and memory
    products are tied to the supplied full physical image and the zero boot image. -/
def Realizes {E : Type} [CommRing E] (data : Data) (challenges : NativeMemory.Challenges E)
    (witness : Witness babyBearModulus importedLayout) (physical : Nat → GKRAddress → F)
    (values : Nat → GKRAddress → E) : Prop :=
  witness.topBits = data.tops ∧
  NativeLookups.queryLocators importedLayoutCircuit = .ok [] ∧
  NativeLookups.TableSidesRead importedLayoutCircuit ∧
  (∀ row < 16777216,
    PlacementAgreement importedLayoutCircuit (physical row) (witness.assignment row) ∧
    Holds importedLayoutCircuit (physical row) ∧
    NativeMemory.Holds importedLayoutCircuit challenges (withSetupAddresses importedLayout row (physical row)) (values row) ∧
    NativeMemory.InitializationHolds importedLayoutCircuit importedLayout challenges
      (withSetupAddresses importedLayout row (physical row)) (values row)) ∧
  (∀ (set : Fin 8) (row : Fin 16777216),
    initToken (p := babyBearModulus) importedLayout data.tops[set.val] row.val = (cell data set row).initialToken 0 ∧
    teardownToken importedLayout importedLayout.sets[set.val] data.tops[set.val] row.val (witness.assignment row.val) =
      terminal data set row) ∧
  outputProduct standaloneArtifact standaloneArtifact.terminal values =
    (witness.teardownTokens.map challenges.memory.encode).prod ∧
  outputProduct standaloneArtifact standaloneArtifact.initial values =
    (witness.initTokens.map challenges.memory.encode).prod

def CompletenessClaim : Prop := ∀ data : Data, data.Admissible →
  ∃ witness physical, ∀ (E : Type) [CommRing E] (challenges : NativeMemory.Challenges E),
    (∀ set : Fin 8, challenges.memory.windows set.val = data.tops[set.val]) →
    ∃ values, Realizes data challenges witness physical values

def CompletenessSatisfiableClaim : Prop := ∃ data : Data, data.Admissible ∧
  ∃ challenges : NativeMemory.Challenges F, (∀ set : Fin 8, challenges.memory.windows set.val = data.tops[set.val]) ∧
  (data.word 0 0).toNat = 1 ∧ (data.time 0 0).toNat = 524289 ∧ challenges.memory.weights 0 = 1 ∧
  ∃ witness physical values, Realizes data challenges witness physical values

end Airbender.InitsTeardowns.Native.Completeness
