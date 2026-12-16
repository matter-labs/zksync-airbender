module

@[expose] public section
/-! # The machine state of Airbender: registers, PC, ROM image, RAM, the non-determinism input

Below `ROM_END` there are two different things. ROM proper: the immutable setup image; instruction fetch and every
LOAD below `ROM_END` read it, and nothing writes it (a STORE there has no next state). Shadow RAM: the RAM cells at
those same low addresses; only delegations (precompiles) reach them, and what they hold never changes what a LOAD
returns. So the state has `rom` (the image) and `mem` (RAM at every address, the shadow region included). -/

namespace RV

abbrev Word := BitVec 32
abbrev Reg  := BitVec 5

/-- The ROM size of a build (zksync-airbender `spec/top-down/00 master.md` on `mb_gkr_compiler`, ROM; the Verifier
builds table of `spec/top-down/10 protocol_appendix.md`, ROM bytes): 2^22 bytes for every build but Unified feeder
(for L1), which runs on the Proth120 wrapper circuit with 2^19 bytes. -/
inductive RomGeometry | regular | l1Wrap

/-- Airbender memory map: ROM `[0, ROM_END g)` (code + constants, read-only), RAM `[ROM_END g, 2^32)` (the rest of
the address space: the verifier initialises `MAX_NUM_INIT_WORDS = 2^30` words,
`full_statement_verifier/src/unrolled_circuit_params.rs`) for LOAD/STORE. Delegations act on RAM at any address
(below `ROM_END g`: shadow RAM). -/
def ROM_END : RomGeometry → Nat
  | .regular => 0x400000
  | .l1Wrap  => 0x80000
def RAM_END : Nat := 0x100000000

/-- Accessing `numBytes` bytes starting at address `addr`: allowed to read (ROM or RAM), allowed to write (RAM only),
aligned (the address is a multiple of the access size). -/
abbrev readable (addr : Word) (numBytes : Nat) : Prop := addr.toNat + numBytes ≤ RAM_END
abbrev writable (g : RomGeometry) (addr : Word) (numBytes : Nat) : Prop :=
  ROM_END g ≤ addr.toNat ∧ addr.toNat + numBytes ≤ RAM_END
abbrev aligned  (addr : Word) (numBytes : Nat) : Prop := addr.toNat % numBytes = 0

variable {g : RomGeometry}

/-- The state of a machine with ROM geometry `g`. -/
structure State (g : RomGeometry) where
  pc      : Word
  regFile : Reg → Word      -- stored values; read registers with `getReg` (x0 always reads as 0)
  rom     : Word → BitVec 8 -- the setup image: fetch and LOADs below `ROM_END` read it; nothing writes it
  mem     : Word → BitVec 8 -- RAM, byte-addressed, little-endian, every address: STOREs write it at `ROM_END` and
                            --   above, delegations anywhere (below `ROM_END`: shadow RAM, which no LOAD reads)
  input   : List Word := []  -- the non-determinism input (CSR 0x7c0): the words not yet read

namespace State
/-- The value an instruction sees in register `i`: x0 is always 0. -/
def getReg (s : State g) (i : Reg) : Word := if i = 0 then 0 else s.regFile i
def setReg (s : State g) (rd : Reg) (value : Word) : State g :=
  { s with regFile := fun i => if i = rd then value else s.regFile i }
/-- Go on to the following instruction. -/
def nextInstr (s : State g) : State g := { s with pc := s.pc + 4 }
def setPC (s : State g) (target : Word) : State g := { s with pc := target }
/-- The bytes a LOAD sees: the ROM image below `ROM_END`, RAM above. -/
def loadView (s : State g) (addr : Word) : BitVec 8 := if addr.toNat < ROM_END g then s.rom addr else s.mem addr
/-- The memory a delegation call reads and writes: RAM at every address, INCLUDING READ-WRITE ACCESS TO THE SHADOW
RAM BELOW `ROM_END` (RAM cells that no LOAD or fetch reads; the ROM image `rom` is never touched). -/
def delegationRAM (s : State g) : Word → BitVec 8 := s.mem
/-- Jump to `target`; no next state unless it is 4-byte aligned (no compressed instructions). -/
def jumpAligned (s : State g) (target : Word) : Option (State g) :=
  if target.toNat % 4 = 0 then some (s.setPC target) else none
end State

/-- The `numBytes` bytes at `addr`, little-endian (lowest address = lowest byte). -/
def read (mem : Word → BitVec 8) (addr : Word) : (numBytes : Nat) → Word
  | 0     => 0
  | n + 1 => (mem addr).zeroExtend 32 ||| (read mem (addr + 1) n <<< 8)

/-- Memory after writing the low `numBytes` bytes of `value` at `addr`, little-endian. -/
def write (mem : Word → BitVec 8) (addr : Word) (value : Word) : (numBytes : Nat) → (Word → BitVec 8)
  | 0     => mem
  | n + 1 => write (fun b => if b = addr then value.setWidth 8 else mem b) (addr + 1) (value >>> 8) n

/-- Store the low `numBytes` bytes of `value` at `addr`. -/
def State.store (s : State g) (addr value : Word) (numBytes : Nat) : State g :=
  { s with mem := write s.mem addr value numBytes }

/-- What a delegation call does: the words it writes (address, value) and the new value of one register. -/
structure Effect where
  writes : List (Word × Word)
  reg    : Reg
  val    : Word

/-- Store the words of `ws` (address, value). -/
def State.storeAll (s : State g) : List (Word × Word) → State g
  | []           => s
  | (a, w) :: ws => (s.store a w 4).storeAll ws

/-- A delegation call's effect on RAM (`delegationRAM`: shadow RAM below `ROM_END` included, read-write), then the
next instruction; no next state unless every write is an aligned word. -/
def State.applyEffect (s : State g) (e : Effect) : Option (State g) :=
  if e.writes.all fun aw => decide (aligned aw.1 4) then
    some ((s.storeAll e.writes).setReg e.reg e.val).nextInstr
  else none

end RV
