import Machine.SailAgreement.Airbender
import Machine.Spec
import Proof.Sail.Monad

/-! Oracle interpreter: resolve a `SailM` computation whose register and memory inputs are known,
without unfolding symbolically. Answers mirror `Machine.applyEffect`; any write, unknown read or error
stops the oracle. Recursion is structural on a fuel counter (one unit per effect). -/

open Sail Sail.ArchSem SailRV32 SailRV32.Functions Machine

namespace Proof

/-- `n` bytes at `addr` if every one is known; mirrors `Machine.readBytes`. -/
def knownBytes (km : Nat → Option (BitVec 8)) (addr : Nat) : (n : Nat) → Option (BitVec (8 * n))
  | 0 => some 0#0
  | n+1 => match knownBytes km (addr+1) n, km addr with
    | some r, some b => some ((by omega : 8 * n + 8 = 8 * (n + 1)) ▸ (r.append b))
    | _, _ => none

/-- The value of an effect when the oracle answers it without writing; `none` otherwise. -/
def oracleEff (known : (r : Register) → Option (RegisterType r)) (knownMem : Nat → Option (BitVec 8)) :
    (eff : InstructionEffect) → Option (InstructionEffect.ret eff)
  | .regRead reg _ => known reg
  | .regWrite .. => none
  | .memRead req =>
      if req.numTag = 0 ∧ req.size ≤ maxRequestBytes then
        (knownBytes knownMem req.address.toNat req.size).map fun v => .ok (v, 0#req.numTag)
      else none
  | .memWrite .. | .getCycleCount | .clockCycle => none
  | .barrier _ | .cacheOp _ | .tlbOp _ | .translationStart _ | .translationEnd _ | .archException _
  | .returnException | .memWriteAnnounce _ | .printMessage _ => some ()

/-- Oracle run with `n` effects of fuel. Resolves choices to index 0 exactly as `runSail` does. -/
def oracleGo {α : Type} (known : (r : Register) → Option (RegisterType r))
    (knownMem : Nat → Option (BitVec 8)) : Nat → SailM α → Option α
  | 0, _ => none
  | _ + 1, .pure a => some a
  | _ + 1, .impure (.inl (.error _)) _ => none
  | n + 1, .impure (.inl (.ok eff)) cont =>
      (oracleEff known knownMem eff).bind fun v => oracleGo known knownMem n (cont v)
  | n + 1, .impure (.inr k) cont =>
      @dite _ (@LT.lt Nat instLTNat 0 k) (Nat.decLt 0 k)
        (fun h => oracleGo known knownMem n (cont (⟨0, h⟩ : Fin k))) (fun _ => none)

/-- Fuel bound: far more effects than any fetch/decode of one instruction performs. -/
def oracleFuel : Nat := 1000

/-- The oracle: `some a` means `m` returns `a` and leaves the state unchanged, for every state that
agrees with `known` and `knownMem`. -/
def runOracle {α : Type} (known : (r : Register) → Option (RegisterType r))
    (knownMem : Nat → Option (BitVec 8)) (m : SailM α) : Option α :=
  oracleGo known knownMem oracleFuel m

/-! Soundness -/

theorem knownBytes_sound (km : Nat → Option (BitVec 8)) (mem : Nat → BitVec 8)
    (hm : ∀ i b, km i = some b → mem i = b) :
    ∀ (n addr : Nat) (v : BitVec (8 * n)), knownBytes km addr n = some v → readBytes mem addr n = v := by
  intro n
  induction n with
  | zero => intro addr v h; simp only [knownBytes] at h; cases h; rfl
  | succ n ih =>
    intro addr v h
    simp only [knownBytes] at h
    split at h
    · rename_i r b hr hb
      cases h
      have h1 := ih (addr+1) r hr
      have h2 := hm addr b hb
      subst h1; subst h2
      rfl
    · simp at h

/-- A request with no tags and at most `maxRequestBytes` bytes passes the request checks. -/
theorem checkRequest_ok {req : MemRequest} (untagged : req.numTag = 0) (small : req.size ≤ maxRequestBytes)
    (s : SailState) : checkRequest req s = .ok () s := by
  have tagFlag : (req.numTag != 0) = false := by simp [untagged]
  have sizeFlag : ¬ maxRequestBytes < req.size := by omega
  simp only [checkRequest, tagFlag, sizeFlag, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]

/-- A memory read that passes the request checks returns the bytes of the state. -/
theorem applyEffect_memRead (req : MemRequest) (s : SailState) (checked : checkRequest req s = .ok () s) :
    applyEffect (.memRead req) s = .ok (.ok (readBytes s.mem req.address.toNat req.size, 0#req.numTag)) s := by
  simp only [applyEffect, bind, EStateM.bind, checked]
  rfl

/-- A memory write that passes the request checks writes the bytes of the value. -/
theorem applyEffect_memWrite (req : MemRequest) (value : BitVec (8 * req.size)) (tags : BitVec req.numTag)
    (s : SailState) (checked : checkRequest req s = .ok () s) :
    applyEffect (.memWrite req value tags) s =
      .ok (.ok ()) { s with mem := writeBytes s.mem req.address.toNat req.size value } := by
  simp only [applyEffect, bind, EStateM.bind, checked]
  rfl

/-- `runSail` runs one effect with a known result, then the continuation. -/
theorem run_effect_ok {α : Type} (eff : InstructionEffect) (cont : InstructionEffect.ret eff → SailM α)
    (σ σ' : SailState) (v : InstructionEffect.ret eff) (h : applyEffect eff σ = .ok v σ') :
    runSail (FreeM.impure (.inl (.ok eff)) cont) σ = runSail (cont v) σ' := by
  rw [runF_def, runF_def]
  show EStateM.bind (applyEffect eff) (fun res => FreeM.liftM _ (cont res)) σ = _
  simp only [EStateM.bind, h]
  rfl

theorem oracleEff_sound (known : (r : Register) → Option (RegisterType r))
    (km : Nat → Option (BitVec 8)) (s : SailState)
    (hk : ∀ r v, known r = some v → s.regs r = v) (hm : ∀ i b, km i = some b → s.mem i = b)
    (eff : InstructionEffect) (v : InstructionEffect.ret eff)
    (h : oracleEff known km eff = some v) : applyEffect eff s = .ok v s := by
  cases eff with
  | regRead reg acc =>
    simp only [oracleEff] at h
    have e : s.regs reg = v := hk reg v h
    show EStateM.Result.ok (s.regs reg) s = EStateM.Result.ok v s
    rw [e]
    rfl
  | regWrite => simp [oracleEff] at h
  | memRead req =>
    simp only [oracleEff] at h
    split at h
    · rename_i hc
      cases hb : knownBytes km req.address.toNat req.size with
      | none => rw [hb] at h; cases h
      | some w =>
        rw [hb] at h
        change some (Except.ok (w, 0#req.numTag)) = some v at h
        cases h
        rw [applyEffect_memRead req s (checkRequest_ok hc.1 hc.2 s), knownBytes_sound km s.mem hm _ _ _ hb]
    · cases h
  | memWrite | getCycleCount | clockCycle => simp [oracleEff] at h
  | barrier _ | cacheOp _ | tlbOp _ | translationStart _ | translationEnd _ | archException _
  | returnException | memWriteAnnounce _ | printMessage _ =>
    simp only [oracleEff] at h; cases h; rfl

theorem liftM_impure_ok {ε σ α Eff : Type} [Effect Eff] (I : (e : Eff) → EStateM ε σ (Effect.ret e))
    (e : Eff) (cont : Effect.ret e → FreeM Eff α) (s : σ) (v : Effect.ret e) (h : I e s = .ok v s) :
    (FreeM.liftM I (FreeM.impure e cont)).run s = (FreeM.liftM I (cont v)).run s := by
  show EStateM.bind (I e) (fun res => FreeM.liftM I (cont res)) s = _
  simp only [EStateM.bind, h]
  rfl

theorem runF_impure_ok {α : Type} (eff : InstructionEffect)
    (cont : InstructionEffect.ret eff → FreeM ((Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice) α)
    (s : SailState) (v : InstructionEffect.ret eff) (h : applyEffect eff s = .ok v s) :
    runSail (FreeM.impure (.inl (.ok eff)) cont) s = runSail (cont v) s := by
  rw [runF_def, runF_def]
  exact liftM_impure_ok _ (Sum.inl (Except.ok eff) : (Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice) cont s v h

theorem runF_choice_pos {α : Type} (k : FinChoice) (hk0 : @LT.lt Nat instLTNat 0 k)
    (cont : Fin k → FreeM ((Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice) α) (s : SailState) :
    runSail (FreeM.impure (.inr k) cont) s = runSail (cont (⟨0, hk0⟩ : Fin k)) s := by
  rw [runF_def, runF_def]
  exact liftM_impure_ok _ (Sum.inr k : (Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice) cont s ⟨0, hk0⟩ (by simp [hk0]; rfl)

theorem oracleGo_sound {α : Type} (known : (r : Register) → Option (RegisterType r))
    (km : Nat → Option (BitVec 8)) (s : SailState)
    (hk : ∀ r v, known r = some v → s.regs r = v) (hm : ∀ i b, km i = some b → s.mem i = b) :
    ∀ (n : Nat) (m : SailM α) (a : α), oracleGo known km n m = some a → runSail m s = .ok a s := by
  intro n
  induction n with
  | zero => intro m a h; simp [oracleGo] at h
  | succ n ih =>
    intro m a h
    match m with
    | .pure x =>
      simp [oracleGo] at h
      subst h
      exact runF_pure _ s
    | .impure (.inl (.error e)) cont => simp [oracleGo] at h
    | .impure (.inl (.ok eff)) cont =>
      simp only [oracleGo] at h
      cases hv : oracleEff known km eff with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, Option.bind_some] at h
        rw [runF_impure_ok eff cont s v (oracleEff_sound known km s hk hm eff v hv)]
        exact ih _ _ h
    | .impure (.inr k) cont =>
      simp only [oracleGo] at h
      by_cases hk0 : @LT.lt Nat instLTNat 0 k
      · rw [dite_eq_left hk0] at h
        rw [runF_choice_pos k hk0 cont s]
        exact ih _ _ h
      · rw [dite_eq_right hk0] at h
        simp at h

theorem runOracle_sound {α : Type} (known : (r : Register) → Option (RegisterType r))
    (km : Nat → Option (BitVec 8)) (s : SailState) {m : SailM α} {a : α}
    (h : runOracle known km m = some a)
    (hk : ∀ r v, known r = some v → s.regs r = v) (hm : ∀ i b, km i = some b → s.mem i = b) :
    runSail m s = .ok a s :=
  oracleGo_sound known km s hk hm _ m a h

/-- After reset, only the memory map depends on the ROM geometry. -/
theorem resetState_regs {g : RV.RomGeometry} {r : Register} (h : r ≠ .pma_regions) :
    (Airbender.resetState g).regs r = (Airbender.resetState .regular).regs r := by
  simp only [Airbender.resetState, SailState.set, Ne.symm h, ↓reduceDIte]

/-- What the oracle knows of any `Configured` state: the registers a program cannot change, as after reset, except
the memory map (it depends on the ROM geometry). -/
noncomputable def knownDemo : (r : Register) → Option (RegisterType r) :=
  fun r => if Airbender.writtenByProgram r ∨ r = .pma_regions then none
    else some ((Airbender.resetState .regular).regs r)

end Proof
