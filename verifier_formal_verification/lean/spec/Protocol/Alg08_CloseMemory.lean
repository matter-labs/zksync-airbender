module
public import Protocol.Core

@[expose] public section

/-! # Algorithm 8, CloseMemory: the register and PC boundary of the memory argument -/

namespace Protocol

/-- A register's (or the PC's) final value and the low and high limbs of its last timestamp: three raw words. -/
structure Cell where
  value : Word
  tsLo : Word
  tsHi : Word

/-- The claimed final state `fin` (Algorithm 1a, step 1): registers `x₀ … x₃₁`, then the PC. -/
structure Final where
  regs : Vector Cell 32
  pc : Cell

/-- `fin` as the 99 words of Algorithm 1a, step 1: `(x_j, ts_j,lo, ts_j,hi)` for each register, then the PC's. -/
def Final.words (fin : Final) : List Word := (fin.regs.toList ++ [fin.pc]).flatMap fun c => [c.value, c.tsLo, c.tsHi]

/-- The verified program's output `y = (x₁₀, …, x₁₇)`. -/
def Final.output (fin : Final) : Vector Word 8 := (fin.regs.extract 10 18).map (·.value)

/-- The previous program-history digest `h_prev = (x₁₈, …, x₂₅)`. -/
def Final.hPrev (fin : Final) : Digest := (fin.regs.extract 18 26).map (·.value)

/-- The shared challenges `r_mem = (r_mem,0, …, r_mem,5, r_mem,η)` (Algorithm 1a, step 2). -/
structure RMem (E : Type) where
  r : Vector E 6
  eta : E

/-- A memory event `t = (addr_space, addr_lo, addr_hi, ts_lo, ts_hi, val_lo, val_hi)` (Algorithm 8, step 2). -/
abbrev Event := Vector Nat 7

/-- The event at `addr` of address space `space` with timestamp limbs `tsLo, tsHi` and value `value`: address and
value as 16-bit limbs. -/
def event (space addr tsLo tsHi value : Nat) : Event :=
  #v[space, addr % 2 ^ 16, addr / 2 ^ 16, tsLo, tsHi, value % 2 ^ 16, value / 2 ^ 16]

/-- `Initial`: each register (address space 0, address `j`) written with 0 at timestamp 0, the PC (address space 2,
address 0) with 0 at timestamp 4. -/
def initialEvents : List Event :=
  (List.range 32).map (fun j => event 0 j 0 0 0) ++ [event 2 0 4 0 0]

/-- `Final`: each register and the PC read at the same addresses, with their values and timestamps in `fin`. -/
def Final.events (fin : Final) : List Event :=
  (List.finRange 32).map (fun (j : Fin 32) => cell 0 j fin.regs[j]) ++ [cell 2 0 fin.pc]
where cell (space addr : Nat) (c : Cell) : Event := event space addr c.tsLo.toNat c.tsHi.toNat c.value.toNat

variable {path : ProvingPath}    -- the proving path the algorithms below run on
local notation "E" => path.E     -- its field, written `E` as in the appendix

/-- The encoding `L(t) = r_mem,η + t₀ + Σⱼ r_mem,j t_{j+1}`, the integers `tᵢ` read in `E` (on BabyBear: mod p). -/
def L (r : RMem E) (t : Event) : E :=
  r.eta + t[0] + r.r[0] * t[1] + r.r[1] * t[2] + r.r[2] * t[3] + r.r[3] * t[4] + r.r[4] * t[5] + r.r[5] * t[6]

/-- Algorithm 8, CloseMemory (code: `prover/src/definitions/mod.rs:345-441`, called at
`full_statement_verifier/src/unrolled_proof_statement.rs:249-264`; `verifier_evm/src/templates/gkr.sol:367-425`). -/
def closeMemory (fin : Final) (r : RMem E) (RS WS : E) : Verifier path Unit := do
  let WS := WS * (initialEvents.map (L r)).prod                                     -- 8.1, 8.2
  let RS := RS * (fin.events.map (L r)).prod                                        -- 8.1, 8.2
  require (RS = WS) "8.3"

end Protocol
