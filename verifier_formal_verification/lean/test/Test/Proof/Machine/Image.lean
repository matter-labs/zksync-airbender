module
public import Test.Machine.Checks
public import Test.Proof.Machine.E4
public import Proof.RV.PolyZMod

@[expose] public section

/-! The image runs of `test/Test/Machine/Checks.lean` from a final theorem (`ProgramCorrectOf`), given facts about each
run that the kernel evaluates (`RunFacts`, proven in `RunFacts.lean`). -/

namespace RV.Checks
open Spec

/-- The five input words of a run. -/
def wOf (r : Expected.Run) : Vector Word 5 := #v[r.x, r.y[0], r.y[1], r.y[2], r.y[3]]

/-- Four words as Ext4 limbs. -/
def limbs (a b c d : Word) : L := ⟨(a.toNat : F), (b.toNat : F), (c.toNat : F), (d.toNat : F)⟩

def limbsV (v : Vector Word 4) : L := limbs v[0] v[1] v[2] v[3]

theorem toE_limbs (a b c d : Word) : toE (limbs a b c d) = ofLimbs (bb a) (bb b) (bb c) (bb d) := rfl

theorem claimOK_iff (w : Vector Word 5) (v : Vector Word 4) :
    claimOK w v ↔ limbsV v = sumL (limbs (blake5 w)[0] (blake5 w)[1] (blake5 w)[2] (blake5 w)[3]) 32 := by
  change toE (limbsV v) = poly4 (toE (limbs _ _ _ _)) ↔ _
  rw [poly4_toE]
  exact ⟨fun h => toE_inj h, fun h => congrArg toE h⟩

theorem toList4 {α : Type} (v : Vector α 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem vec4 {α : Type} (v : Vector α 4) : #v[v[0], v[1], v[2], v[3]] = v := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem canon {w c : Word} (hw : w.toNat < BabyBearP) (hc : c.toNat < BabyBearP)
    (h : (w.toNat : F) = (c.toNat : F)) : w = c := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hc] at this
  exact BitVec.eq_of_toNat_eq this

/-- What the kernel evaluates about a run, apart from the images. -/
structure RunFacts (r : Expected.Run) : Prop where
  x : r.x.toNat ≤ P
  y : ∀ i : Fin 4, r.y[i].toNat < BabyBearP
  path : r.path.length ≤ 32
  deep : r.deepPath.length = 33
  claim : limbsV r.v = sumL (limbs (blake5 (wOf r))[0] (blake5 (wOf r))[1] (blake5 (wOf r))[2] (blake5 (wOf r))[3]) 32
  badClaim : limbsV (r.v.set 0 (r.v[0] + 1)) ≠ limbsV r.v
  root : merkleRoot (blake5 (wOf r)) r.path = r.root
  badRoot : r.root.set 0 (r.root[0] + 1) ≠ r.root
  out0 : r.out[0] = combine r.x
  out1 : r.out[1].toNat < P ∧ r.out[1].toNat ≠ 0 ∧ r.out[1].toNat % P = polyW Code.COEFFS r.x.toNat % P
  outLt : ∀ i : Fin 4, r.out[2 + i.val].toNat < BabyBearP
  out4 : limbs r.out[2] r.out[3] r.out[4] r.out[5] = sumL (limbsV r.y) 32
  out6 : r.out[6] = (blake5 (wOf r))[0] ∧ r.out[7] = (blake5 (wOf r))[1]

theorem input_eq (r : Expected.Run) (v : Vector Word 4) (root : Vector Word 8) (path : List MerkleStep) :
    input r v root path =
      r.x :: r.y[0] :: r.y[1] :: r.y[2] :: r.y[3] :: v[0] :: v[1] :: v[2] :: v[3] :: (pathInput root path ++ []) := by
  rw [input, toList4 r.y, toList4 v, List.append_nil]; rfl

theorem assumptions_of {bytes : Array (BitVec 8)} {r : Expected.Run} (F : RunFacts r) {v : Vector Word 4}
    {root : Vector Word 8} {path : List MerkleStep} (hlen : path.length < 2 ^ 32) {start : State .regular}
    (hb : Boots bytes (input r v root path) start) :
    Assumptions bytes start r.x r.y[0] r.y[1] r.y[2] r.y[3] v[0] v[1] v[2] v[3] root path [] :=
  ⟨hb.1, hb.2.1, hb.2.2.1, by rw [hb.2.2.2, input_eq], hlen, F.x, F.y 0, F.y 1, F.y 2, F.y 3⟩

theorem stuck_of {bytes : Array (BitVec 8)} {halt : Nat} (H : ProgramCorrectOf .regular bytes halt)
    {r : Expected.Run} (F : RunFacts r) {v : Vector Word 4} {root : Vector Word 8} {path : List MerkleStep}
    (hlen : path.length < 2 ^ 32) (hbad : ¬ (claimOK (wOf r) v ∧ pathOK (wOf r) root path)) :
    Stuck bytes (input r v root path) := by
  intro start hb
  refine ((H start _ _ _ _ _ _ _ _ _ root path [] (assumptions_of F hlen hb)).2 ?_).1
  rwa [vec4 v]

theorem halts_of {bytes : Array (BitVec 8)} {halt : Nat} (H : ProgramCorrectOf .regular bytes halt)
    {r : Expected.Run} (F : RunFacts r) : Halts bytes halt (input r r.v r.root r.path) r.out := by
  intro start hb
  have hlen : r.path.length < 2 ^ 32 := by have := F.path; omega
  have hok : claimOK (wOf r) r.v ∧ pathOK (wOf r) r.root r.path :=
    ⟨(claimOK_iff _ _).2 F.claim, F.path, F.root⟩
  rw [← vec4 r.v] at hok
  obtain ⟨n, W, hrun, hpc, r10, r11le, r11, rlt, rl, r16, r17, -, -⟩ :=
    (H start _ _ _ _ _ _ _ _ _ _ _ [] (assumptions_of F hlen hb)).1 hok
  refine ⟨n, W, hrun, hpc, ?_⟩
  have e11 : W.getReg 11 = r.out[1] := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (r11.trans (polyW_zmod _).symm)
    obtain ⟨o1, o1z, o1m⟩ := F.out1
    rw [← o1m, Nat.mod_eq_of_lt o1] at h
    apply BitVec.eq_of_toNat_eq
    rcases Nat.lt_or_ge (W.getReg 11).toNat P with hl | hl
    · rwa [Nat.mod_eq_of_lt hl] at h
    · rw [show (W.getReg 11).toNat = P by change (W.getReg 11).toNat ≤ P at r11le; omega, Nat.mod_self] at h
      exact absurd h.symm o1z
  have hl : limbs (W.getReg 12) (W.getReg 13) (W.getReg 14) (W.getReg 15) =
      limbs r.out[2] r.out[3] r.out[4] r.out[5] := by
    apply toE_inj
    rw [toE_limbs, rl, F.out4, ← poly4_toE]
    rfl
  obtain ⟨h12, h13, h14, h15⟩ := Fields.BabyBear.E4.mk.inj hl
  have c : ∀ (i : Reg) (j : Fin 4), i.toNat = 12 + j.val → (W.getReg i).toNat < BabyBearP ∧
      r.out[2 + j.val].toNat < BabyBearP := fun i j h => ⟨rlt i (by omega) (by omega), F.outLt j⟩
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  interval_cases i
  · exact r10.trans F.out0.symm
  · exact e11
  · exact canon (c 12 0 rfl).1 (c 12 0 rfl).2 h12
  · exact canon (c 13 1 rfl).1 (c 13 1 rfl).2 h13
  · exact canon (c 14 2 rfl).1 (c 14 2 rfl).2 h14
  · exact canon (c 15 3 rfl).1 (c 15 3 rfl).2 h15
  · exact r16.trans F.out6.1.symm
  · exact r17.trans F.out6.2.symm

/-- The image as ROM (zero past it), registers and RAM zero; input `ws`. -/
def bootState (bytes : Array (BitVec 8)) (ws : List Word) : State .regular :=
  { pc := 0, regFile := fun _ => 0, rom := fun a => if h : a.toNat < bytes.size then bytes[a.toNat] else 0,
    mem := fun _ => 0, input := ws }

theorem boots (bytes : Array (BitVec 8)) (hrom : bytes.size ≤ 2 ^ 32) (ws : List Word) :
    Boots bytes ws (bootState bytes ws) := by
  refine ⟨rfl, fun i hi => ?_, fun _ _ _ => rfl, rfl⟩
  have : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  simp only [bootState, this, hi, dite_true]

theorem runs_of {bytes : Array (BitVec 8)} {halt : Nat} (H : ProgramCorrectOf .regular bytes halt)
    (hrom : bytes.size ≤ 2 ^ 32) (hF : ∀ r ∈ Expected.runs, RunFacts r)
    (hD : ∀ r ∈ Expected.runs, merkleRoot (blake5 (wOf r)) r.deepPath = r.deepRoot) : Runs bytes halt := by
  intro r hr
  have F := hF r hr
  refine ⟨⟨_, boots bytes hrom _⟩, halts_of H F, stuck_of H F (by have := F.path; omega) fun h => F.badClaim ?_,
    stuck_of H F (by have := F.path; omega) fun h => F.badRoot ?_,
    hD r hr, stuck_of H F (by rw [F.deep]; decide) fun h => absurd h.2.1 (by rw [F.deep]; decide)⟩
  · exact ((claimOK_iff _ _).1 h.1).trans F.claim.symm
  · exact h.2.2.symm.trans F.root

end RV.Checks
