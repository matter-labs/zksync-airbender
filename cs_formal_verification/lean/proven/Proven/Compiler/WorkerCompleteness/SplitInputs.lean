module
public import Human.Compiler.SplitCompleteness
public import Proven.Compiler.WorkerCompleteness.Parity
public import Proven.Compiler.WorkerCompleteness.ThetaFull
public import Proven.Compiler.WorkerCompleteness.ChiFull
public import Proven.Arithmetic.Word

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.SplitInputs
open Arithmetic Trace Keccak.Split NonVacuous.KeccakSplitSpan
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

def input {kind : Kind} (x : Split.Operands kind) : RowInput :=
  ⟨x.index.val,x.read,x.previous,x.invocation⟩

theorem read_bounded {kind : Kind} (x : Split.Operands kind) (j : Nat) : (x.read j).Bounded := by
  unfold Split.Operands.read
  split
  · exact ⟨by have h := SetupProofs.controlAt_lt x.index.isLt; change controlAt x.index.val < 65536; omega,by change 0 < 65536; decide⟩
  · split <;> exact Word.ofBitVec_bound _

theorem pointer {kind : Kind} (x : Split.Operands kind) (admissible : x.Admissible) :
    ((input x).read 1).Bounded ∧ ((input x).read 1).lo%256 = 0 := by
  refine ⟨read_bounded x 1,?_⟩
  change (x.pointer.toNat%65536)%256 = 0
  have aligned := admissible.aligned
  omega

theorem theta_clocks (x : Split.Operands .thetaRho) (admissible : x.Admissible) : ThetaRho.Clocks (input x) := by
  rcases admissible.schedule with impossible | schedule
  · cases impossible
  have before : 4*Split.distance .thetaRho x.index.val 12 = ThetaFull.beforeDistance (input x) := by
    have bound := Nat.mod_lt x.index.val (by decide : 0 < 5)
    generalize h : x.index.val%5 = k at bound
    unfold Split.distance ThetaFull.beforeDistance ThetaRho.flag input
    simp only [Nat.reduceLT,↓reduceIte]
    rw [h]
    interval_cases k <;> decide
  have after : 4*Split.distance .thetaRho x.index.val 14 = ThetaFull.afterDistance (input x) := by
    have bound := Nat.mod_lt x.index.val (by decide : 0 < 5)
    generalize h : x.index.val%5 = k at bound
    unfold Split.distance ThetaFull.afterDistance ThetaRho.flag input
    simp only [Nat.reduceLT,↓reduceIte]
    rw [h]
    interval_cases k <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · change x.previous 0+4 = x.invocation+2
    simpa [Split.distance] using schedule 0 (by decide)
  · change x.previous 2+20 = x.invocation+2
    simpa [Split.distance] using schedule 2 (by decide)
  · change x.previous 12+ThetaFull.beforeDistance (input x) = x.invocation+2
    rw [←before]
    exact schedule 12 (by decide)
  · change x.previous 14+ThetaFull.afterDistance (input x) = x.invocation+2
    rw [←after]
    exact schedule 14 (by decide)

theorem chi_clocks (x : Split.Operands .chi5) (admissible : x.Admissible) : Chi.Clocks (input x) := by
  rcases admissible.schedule with impossible | schedule
  · cases impossible
  constructor
  · change x.previous 0+4 = x.invocation+2
    simpa [Split.distance] using schedule 0 (by decide)
  · have h := schedule 2 (by decide)
    simp only [Split.distance,Nat.reduceLT,↓reduceIte,Nat.reduceSub,Nat.reduceDiv,Nat.sub_zero] at h
    change x.previous 2+4*(5+x.index.val%5) = x.invocation+2
    omega
  · have h := schedule 4 (by decide)
    simp only [Split.distance,Nat.reduceLT,↓reduceIte,Nat.reduceSub,Nat.reduceDiv] at h
    change x.previous 4+4*(4+x.index.val%5) = x.invocation+2
    omega
  · have h := schedule 6 (by decide)
    simp only [Split.distance,Nat.reduceLT,↓reduceIte,Nat.reduceSub,Nat.reduceDiv] at h
    change x.previous 6+4*(3+x.index.val%5) = x.invocation+2
    omega
  · have h := schedule 8 (by decide)
    simp only [Split.distance,Nat.reduceLT,↓reduceIte,Nat.reduceSub,Nat.reduceDiv] at h
    change x.previous 8+4*(2+x.index.val%5) = x.invocation+2
    omega
  · have h := schedule 10 (by decide)
    simp only [Split.distance,Nat.reduceLT,↓reduceIte,Nat.reduceSub,Nat.reduceDiv] at h
    change x.previous 10+4*(1+x.index.val%5) = x.invocation+2
    omega

noncomputable def parity (x : Split.Operands .columnParity) (h : x.Admissible) : WorkerCertificate :=
  Parity.native (input x) x.index.isLt (pointer x h) (fun j _ => read_bounded x j) x.kind h.clock h.capacity h.previous

noncomputable def theta (x : Split.Operands .thetaRho) (h : x.Admissible) : WorkerCertificate :=
  ThetaFull.native (input x) x.index.isLt (pointer x h) (fun j _ => read_bounded x j) x.kind h.clock (theta_clocks x h)

noncomputable def chi (x : Split.Operands .chi5) (h : x.Admissible) : WorkerCertificate :=
  ChiFull.native (input x) x.index.isLt (pointer x h) (fun j _ => read_bounded x j) x.kind h.clock (chi_clocks x h)

end Airbender.Compiler.WorkerCompleteness.SplitInputs
