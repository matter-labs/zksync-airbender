module
public import Proven.Compiler.WorkerCompleteness.SplitAddresses

@[expose] public section
namespace Airbender.Compiler.WorkerCompleteness.SplitClocks
open Arithmetic Trace Keccak.Split
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
local notation "F" => ZMod babyBearModulus

theorem write_shape (row : Native.Row babyBearModulus) (i : Fin row.ports.size) :
    (row.writeToken row.ports[i.val]).time = (row.assignment 1+2,row.assignment 2) := by
  cases row with
  | mk kind w => cases kind <;> fin_cases i <;> rfl

theorem write_time (time : Nat) (aligned : time%4 = 1) :
    (((time%524288 : Nat) : F)+2,((time/524288 : Nat) : F)) = clock (time+2) := by
  have noCarry := Trace.Construction.WorkerClock.no_carry time aligned
  simp only [clock,Trace.clock,Trace.timestampBase,noCarry.1,noCarry.2,Nat.cast_add,Nat.cast_ofNat]

theorem parity_shape (w : Nat → F) (i : Fin 14) :
    (readToken w ((⟨.columnParity,w⟩ : Native.Row babyBearModulus).ports[i.val])).time =
      (w (123+3*i.val),w (123+3*i.val+1)) := by
  fin_cases i <;> rfl

theorem parity_read (x : Split.Operands .columnParity) (i : Fin 14) :
    (readToken (Parity.assignment (SplitInputs.input x))
      ((⟨.columnParity,Parity.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).time =
      clock (x.previous (Split.representative .columnParity i.val)) := by
  rw [parity_shape]
  have fields := Trace.Construction.WorkerClock.previous_fields 123 14 x.invocation x.previous
    (NonVacuous.KeccakSplitSpan.Parity.assignment (p := babyBearModulus) (Parity.baseline (SplitInputs.input x)))
    i.val i.isLt (by decide)
  exact Prod.ext fields.1 fields.2.1

theorem theta_read (x : Split.Operands .thetaRho) (i : Fin 16) :
    (readToken (ThetaFull.assignment (SplitInputs.input x)) ((⟨.thetaRho,ThetaFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).time =
      clock (x.previous (Split.representative .thetaRho i.val)) := by
  fin_cases i
  · change ((ThetaFull.assignment (SplitInputs.input x)) 189,(ThetaFull.assignment (SplitInputs.input x)) 190) = clock (x.previous 0)
    exact Prod.ext (ThetaFull.at_189 (SplitInputs.input x)) (ThetaFull.at_190 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 189,(ThetaFull.assignment (SplitInputs.input x)) 190) = clock (x.previous 0)
    exact Prod.ext (ThetaFull.at_189 (SplitInputs.input x)) (ThetaFull.at_190 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 191,(ThetaFull.assignment (SplitInputs.input x)) 192) = clock (x.previous 2)
    exact Prod.ext (ThetaFull.at_191 (SplitInputs.input x)) (ThetaFull.at_192 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 193,(ThetaFull.assignment (SplitInputs.input x)) 194) = clock (x.previous 12)
    exact Prod.ext (ThetaFull.at_193 (SplitInputs.input x)) (ThetaFull.at_194 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 193,(ThetaFull.assignment (SplitInputs.input x)) 194) = clock (x.previous 12)
    exact Prod.ext (ThetaFull.at_193 (SplitInputs.input x)) (ThetaFull.at_194 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 195,(ThetaFull.assignment (SplitInputs.input x)) 196) = clock (x.previous 14)
    exact Prod.ext (ThetaFull.at_195 (SplitInputs.input x)) (ThetaFull.at_196 (SplitInputs.input x))
  · change ((ThetaFull.assignment (SplitInputs.input x)) 195,(ThetaFull.assignment (SplitInputs.input x)) 196) = clock (x.previous 14)
    exact Prod.ext (ThetaFull.at_195 (SplitInputs.input x)) (ThetaFull.at_196 (SplitInputs.input x))

theorem chi_read (x : Split.Operands .chi5) (i : Fin 12) :
    (readToken (ChiFull.assignment (SplitInputs.input x)) ((⟨.chi5,ChiFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).time =
      clock (x.previous (Split.representative .chi5 i.val)) := by
  fin_cases i
  · change ((ChiFull.assignment (SplitInputs.input x)) 175,(ChiFull.assignment (SplitInputs.input x)) 176) = clock (x.previous 0)
    exact Prod.ext (ChiFull.at_175 (SplitInputs.input x)) (ChiFull.at_176 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 175,(ChiFull.assignment (SplitInputs.input x)) 176) = clock (x.previous 0)
    exact Prod.ext (ChiFull.at_175 (SplitInputs.input x)) (ChiFull.at_176 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 177,(ChiFull.assignment (SplitInputs.input x)) 178) = clock (x.previous 2)
    exact Prod.ext (ChiFull.at_177 (SplitInputs.input x)) (ChiFull.at_178 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 177,(ChiFull.assignment (SplitInputs.input x)) 178) = clock (x.previous 2)
    exact Prod.ext (ChiFull.at_177 (SplitInputs.input x)) (ChiFull.at_178 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 179,(ChiFull.assignment (SplitInputs.input x)) 180) = clock (x.previous 4)
    exact Prod.ext (ChiFull.at_179 (SplitInputs.input x)) (ChiFull.at_180 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 179,(ChiFull.assignment (SplitInputs.input x)) 180) = clock (x.previous 4)
    exact Prod.ext (ChiFull.at_179 (SplitInputs.input x)) (ChiFull.at_180 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 181,(ChiFull.assignment (SplitInputs.input x)) 182) = clock (x.previous 6)
    exact Prod.ext (ChiFull.at_181 (SplitInputs.input x)) (ChiFull.at_182 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 181,(ChiFull.assignment (SplitInputs.input x)) 182) = clock (x.previous 6)
    exact Prod.ext (ChiFull.at_181 (SplitInputs.input x)) (ChiFull.at_182 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 183,(ChiFull.assignment (SplitInputs.input x)) 184) = clock (x.previous 8)
    exact Prod.ext (ChiFull.at_183 (SplitInputs.input x)) (ChiFull.at_184 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 183,(ChiFull.assignment (SplitInputs.input x)) 184) = clock (x.previous 8)
    exact Prod.ext (ChiFull.at_183 (SplitInputs.input x)) (ChiFull.at_184 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 185,(ChiFull.assignment (SplitInputs.input x)) 186) = clock (x.previous 10)
    exact Prod.ext (ChiFull.at_185 (SplitInputs.input x)) (ChiFull.at_186 (SplitInputs.input x))
  · change ((ChiFull.assignment (SplitInputs.input x)) 185,(ChiFull.assignment (SplitInputs.input x)) 186) = clock (x.previous 10)
    exact Prod.ext (ChiFull.at_185 (SplitInputs.input x)) (ChiFull.at_186 (SplitInputs.input x))

theorem parity_write (x : Split.Operands .columnParity) (admissible : x.Admissible) (i : Fin 14) :
    ((⟨.columnParity,Parity.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).writeToken
      ((⟨.columnParity,Parity.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).time = clock (x.invocation+2) := by
  rw [write_shape]
  exact write_time x.invocation admissible.clock

theorem theta_write (x : Split.Operands .thetaRho) (admissible : x.Admissible) (i : Fin 16) :
    ((⟨.thetaRho,ThetaFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).writeToken
      ((⟨.thetaRho,ThetaFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).time = clock (x.invocation+2) := by
  rw [write_shape]
  exact write_time x.invocation admissible.clock

theorem chi_write (x : Split.Operands .chi5) (admissible : x.Admissible) (i : Fin 12) :
    ((⟨.chi5,ChiFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).writeToken
      ((⟨.chi5,ChiFull.assignment (SplitInputs.input x)⟩ : Native.Row babyBearModulus).ports[i.val])).time = clock (x.invocation+2) := by
  rw [write_shape]
  exact write_time x.invocation admissible.clock

end Airbender.Compiler.WorkerCompleteness.SplitClocks
