module
public import Proven.UnifiedReduced.Modular.FrameConstruction.Model
public import Proven.Trace.Construction.Clock

@[expose] public section
namespace Airbender.UnifiedReduced.Modular.FrameConstruction
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

structure Frame.Valid (profile : Standard.Profile) (frame : Frame (ZMod profile.modulus)) : Prop where
  pcLow : 4 + frame.pc.1 - frame.nextPC.1 - 65536 * frame.pcCarry = 0
  pcHigh : frame.pc.2 - frame.nextPC.2 + frame.pcCarry = 0
  pcBoolean : frame.pcCarry * (frame.pcCarry - 1) = 0
  clockBoolean :
    let delta := 4 + frame.clock.1 - frame.nextClock.1
    profile.clockSquare * delta * delta - profile.clockInv * delta = 0
  clockHigh :
    frame.nextClock.2 - frame.clock.2 - profile.clockInv * (4 + frame.clock.1 - frame.nextClock.1) = 0
  borrowBoolean : ∀ i, frame.borrows i * (frame.borrows i - 1) = 0

/-- Architectural frame parameters, before any circuit columns are assigned. -/
structure Parameters where
  pc : Nat
  time : Nat
  registers : Fin 3 → BitVec 5
  previous : Fin 3 → Nat

def carry (base n : Nat) : Nat := (n % base + 4) / base

def Parameters.frame {p : Nat} (s : Parameters) : Frame (ZMod p) where
  pc := ((s.pc % 65536 : Nat), (s.pc / 65536 : Nat))
  nextPC := (((s.pc + 4) % 65536 : Nat), ((s.pc + 4) / 65536 : Nat))
  clock := Trace.Construction.Clock.encode s.time
  nextClock := Trace.Construction.Clock.encode (s.time + 4)
  pcCarry := carry 65536 s.pc
  rs1 := (s.registers 0).toNat
  rs2 := (s.registers 1).toNat
  rd := (s.registers 2).toNat
  previous i := Trace.Construction.Clock.encode (s.previous i)
  borrows i := Trace.Construction.Clock.borrow (s.previous i) (s.time + i.val)

private theorem increment (base n : Nat) (which : base = 65536 ∨ base = 524288) :
    n % base + 4 = (n + 4) % base + base * carry base n ∧
      (n + 4) / base = n / base + carry base n ∧
      (carry base n = 0 ∨ carry base n = 1) := by
  have positive : 0 < base := by rcases which with rfl | rfl <;> decide
  have first := Nat.mod_add_div n base
  have second := Nat.mod_add_div (n + 4) base
  have third := Nat.mod_add_div (n % base + 4) base
  have low := Nat.mod_lt n positive
  have lowNext := Nat.mod_lt (n + 4) positive
  have lowCarry := Nat.mod_lt (n % base + 4) positive
  have modEq := Nat.add_mod n 4 base
  rcases which with rfl | rfl <;> unfold carry <;> omega

private theorem cast_boolean {p n : Nat} (small : n = 0 ∨ n = 1) :
    (n : ZMod p) * ((n : ZMod p) - 1) = 0 := by
  rcases small with rfl | rfl <;> simp

/-- PC and clock carry laws and memory-clock borrow bits follow from natural arithmetic. -/
theorem Parameters.valid (s : Parameters) (profile : Standard.Profile) :
    Frame.Valid profile s.frame := by
  have pc := increment 65536 s.pc (Or.inl rfl)
  have clock := increment 524288 s.time (Or.inr rfl)
  have pcLow := congrArg (fun n : Nat => (n : ZMod profile.modulus)) pc.1
  have pcHigh := congrArg (fun n : Nat => (n : ZMod profile.modulus)) pc.2.1
  have clockLow := congrArg (fun n : Nat => (n : ZMod profile.modulus)) clock.1
  have clockHigh := congrArg (fun n : Nat => (n : ZMod profile.modulus)) clock.2.1
  push_cast at pcLow pcHigh clockLow clockHigh
  have inverse := profile.clockInv_correct
  have clockCarry : (profile.clockInv : ZMod profile.modulus) *
      (4 + (s.time % 524288 : Nat) - ((s.time + 4) % 524288 : Nat)) =
      (carry 524288 s.time : ZMod profile.modulus) := by
    linear_combination profile.clockInv * clockLow + (carry 524288 s.time : ZMod profile.modulus) * inverse
  refine ⟨?_, ?_, cast_boolean pc.2.2, ?_, ?_, ?_⟩
  · change 4 + (s.pc % 65536 : Nat) - ((s.pc + 4) % 65536 : Nat) -
      (65536 : ZMod profile.modulus) * (carry 65536 s.pc : Nat) = 0
    linear_combination pcLow
  · change (s.pc / 65536 : Nat) - ((s.pc + 4) / 65536 : Nat) +
      (carry 65536 s.pc : ZMod profile.modulus) = 0
    linear_combination -pcHigh
  · change (profile.clockSquare : ZMod profile.modulus) *
      (4 + ((s.time % 524288 : Nat) : ZMod profile.modulus) - (((s.time + 4) % 524288 : Nat) : ZMod profile.modulus)) *
      (4 + ((s.time % 524288 : Nat) : ZMod profile.modulus) - (((s.time + 4) % 524288 : Nat) : ZMod profile.modulus)) - profile.clockInv *
      (4 + ((s.time % 524288 : Nat) : ZMod profile.modulus) - (((s.time + 4) % 524288 : Nat) : ZMod profile.modulus)) = 0
    rw [← profile.clockSquare_correct]
    have boolean := cast_boolean (p := profile.modulus) clock.2.2
    linear_combination boolean + (profile.clockInv *
      (4 + (s.time % 524288 : Nat) - ((s.time + 4) % 524288 : Nat)) +
      (carry 524288 s.time : ZMod profile.modulus) - 1) * clockCarry
  · change ((s.time + 4) / 524288 : Nat) - (s.time / 524288 : Nat) -
      (profile.clockInv : ZMod profile.modulus) *
        (4 + (s.time % 524288 : Nat) - ((s.time + 4) % 524288 : Nat)) = 0
    linear_combination clockHigh - clockCarry
  · intro i
    exact cast_boolean (Trace.Construction.Clock.borrow_boolean _ _)

end Airbender.UnifiedReduced.Modular.FrameConstruction
