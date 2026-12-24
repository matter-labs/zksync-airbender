module
public import Proven.Compiler.LegacyCompleteness.Ports

@[expose] public section
namespace Airbender.Compiler.LegacyCompleteness
open NativeArithmetic Arithmetic Trace NonVacuous NonVacuous.KeccakSpan WorkerCompleteness
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

theorem effects (x : Operands) (h : x.Admissible) : Keccak.Native.RowEffects (Clock.assignment (input x)) := by
  apply Keccak.Native.Proofs.native_effects (by decide) (by decide)
    (Clock.body (input x) (input_reads x h) (input_pointer x h)) rfl
  intro port member
  obtain ⟨i,bound,rfl⟩ := Array.mem_iff_getElem.mp member
  change ((⟨.keccak,Clock.assignment (input x)⟩ : Delegation.Row babyBearModulus).readWord ⟨i,bound⟩).Bounded
  rw [reads x h ⟨i,bound⟩]
  exact expected_bounded x h i

noncomputable def ofOperands (x : Operands) (h : x.Admissible) : Certificate :=
  native (input x) (input_reads x h) (input_pointer x h) h.clock h.capacity h.previous

theorem realizes (x : Operands) (h : x.Admissible) : Realizes x (ofOperands x h) := by
  refine ⟨rfl,?_,effects x h⟩
  intro i
  exact ⟨reads x h i,addresses x h i,previous x i,write_bounds x h i,writes x h i⟩

theorem complete : CompletenessClaim := by
  intro x h
  exact ⟨ofOperands x h,realizes x h⟩

/-- A nonzero theta operand and a timestamp carry at the full native interface. -/
def witness : Operands where
  state := ⟨3,0,0⟩
  pointer := 0x400000#32
  limbs lane := #v[if lane.val = 5 then 1 else 0,0,0,0]
  previous _ := 524287
  invocation := 524289

theorem witness_valid : witness.Admissible := by
  refine ⟨?_,by decide,by decide,by decide,?_⟩
  · intro lane limb
    fin_cases limb
    · change (if lane.val = 5 then 1 else 0) < 65536
      split_ifs <;> decide
    all_goals change 0 < 65536; decide
  · intro _ _
    change 524287 < 524291
    decide

theorem nonvacuous : CompletenessSatisfiableClaim := by
  refine ⟨witness,witness_valid,rfl,rfl,rfl,rfl,ofOperands witness witness_valid,realizes witness witness_valid,?_⟩
  change Keccak.Native.writtenLane (Clock.assignment (input witness)) 0 = 1 ∧
    Keccak.Native.readLane (Clock.assignment (input witness)) 0 = 0
  constructor <;> kernel_rfl

end Airbender.Compiler.LegacyCompleteness
