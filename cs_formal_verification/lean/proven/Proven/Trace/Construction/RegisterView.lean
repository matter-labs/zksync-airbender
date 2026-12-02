module
public import Proven.Trace.Construction.RegisterPorts
public import Proven.Trace.Construction.Registers
public import Proven.Trace.Construction.RegisterSchedule
public import Proven.Trace.Construction.Word

@[expose] public section
namespace Airbender.Trace.Construction.RegisterView
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- Architectural values for the three native register ports. -/
structure View where
  time : Nat
  regs : Fin 3 → RV.Reg
  previous : Fin 3 → Nat
  reads : Fin 3 → BitVec 32
  output : BitVec 32

def View.bank {p : Nat} (view : View) : Nat → ZMod p
  | 2 => (view.time % 524288 : Nat) | 3 => (view.time / 524288 : Nat)
  | 5 => (view.regs 0).toNat | 38 => (view.regs 1).toNat | 44 => (view.regs 2).toNat
  | 34 => (view.previous 0 % 524288 : Nat) | 35 => (view.previous 0 / 524288 : Nat)
  | 40 => (view.previous 1 % 524288 : Nat) | 41 => (view.previous 1 / 524288 : Nat)
  | 46 => (view.previous 2 % 524288 : Nat) | 47 => (view.previous 2 / 524288 : Nat)
  | 36 => ((view.reads 0).toNat % 65536 : Nat) | 37 => ((view.reads 0).toNat / 65536 : Nat)
  | 42 => ((view.reads 1).toNat % 65536 : Nat) | 43 => ((view.reads 1).toNat / 65536 : Nat)
  | 48 => ((view.reads 2).toNat % 65536 : Nat) | 49 => ((view.reads 2).toNat / 65536 : Nat)
  | 50 => (view.output.toNat % 65536 : Nat) | 51 => (view.output.toNat / 65536 : Nat)
  | _ => 0

def View.tokens {p : Nat} (view : View) : List (MemoryToken p × MemoryToken p) :=
  [(⟨(Cell.register (view.regs 0)).addressCode, Clock.encode (view.previous 0), Registers.code (view.reads 0)⟩,
    ⟨(Cell.register (view.regs 0)).addressCode, Clock.encode view.time, Registers.code (view.reads 0)⟩),
   (⟨(Cell.register (view.regs 1)).addressCode, Clock.encode (view.previous 1), Registers.code (view.reads 1)⟩,
    ⟨(Cell.register (view.regs 1)).addressCode, Clock.encode (view.time + 1), Registers.code (view.reads 1)⟩),
   (⟨(Cell.register (view.regs 2)).addressCode, Clock.encode (view.previous 2), Registers.code (view.reads 2)⟩,
    ⟨(Cell.register (view.regs 2)).addressCode, Clock.encode (view.time + 2), Registers.code view.output⟩)]

theorem register_val {p : Nat} [CircuitField p] (reg : RV.Reg) :
    (reg.toNat : ZMod p).val = reg.toNat := by
  apply ZMod.val_natCast_of_lt
  exact lt_trans reg.isLt (lt_trans (by decide : 2^5 < 2^30) CircuitField.limbCapacity)

theorem low_val {p : Nat} [CircuitField p] (value : BitVec 32) :
    ((value.toNat % 65536 : Nat) : ZMod p).val = value.toNat % 65536 := by
  simpa only [WordEncoding.word, Arithmetic.Word.ofBitVec, Arithmetic.limbBase] using
    congrArg Arithmetic.Word.lo (WordEncoding.ofBitVec (p := p) value)

theorem high_val {p : Nat} [CircuitField p] (value : BitVec 32) :
    ((value.toNat / 65536 : Nat) : ZMod p).val = value.toNat / 65536 := by
  simpa only [WordEncoding.word, Arithmetic.Word.ofBitVec, Arithmetic.limbBase] using
    congrArg Arithmetic.Word.hi (WordEncoding.ofBitVec (p := p) value)

theorem clock_offset {p : Nat} (time offset : Nat) (aligned : time % 4 = 0) (small : offset < 4) :
    ((Clock.encode (p := p) time).1 + (offset : ZMod p), (Clock.encode (p := p) time).2) =
      Clock.encode (time + offset) := by
  have parts := Clock.access_no_carry time offset aligned small
  simp only [Clock.encode, parts.1, parts.2, Nat.cast_add]

/-- The imported register-only ports are exactly the canonical architectural tokens. -/
theorem steps_bank {p : Nat} [CircuitField p] (view : View) (aligned : view.time % 4 = 0) :
    RegisterPorts.steps (view.bank (p := p)) = view.tokens := by
  have one := Clock.access_no_carry view.time 1 aligned (by decide)
  have two := Clock.access_no_carry view.time 2 aligned (by decide)
  dsimp only [RegisterPorts.steps, RegisterPorts.wordCode, RegisterPorts.address, View.bank, View.tokens]
  simp only [register_val, low_val, high_val]
  simp [Cell.addressCode, Registers.code, Arithmetic.Word.ofBitVec, Arithmetic.limbBase,
    Clock.encode, one.1, one.2, two.1, two.2, Nat.cast_add]

def rawColumns : List Nat := [2,3,5,34,35,36,37,38,40,41,42,43,44,46,47,48,49,50,51]
def columns : List Nat := rawColumns ++ [28,29,39,45]

theorem steps_congr {p : Nat} (left right : Nat → ZMod p)
    (same : ∀ i ∈ rawColumns, left i = right i) : RegisterPorts.steps left = RegisterPorts.steps right := by
  have h2 := same 2 (by decide)
  have h3 := same 3 (by decide)
  have h5 := same 5 (by decide)
  have h34 := same 34 (by decide)
  have h35 := same 35 (by decide)
  have h36 := same 36 (by decide)
  have h37 := same 37 (by decide)
  have h38 := same 38 (by decide)
  have h40 := same 40 (by decide)
  have h41 := same 41 (by decide)
  have h42 := same 42 (by decide)
  have h43 := same 43 (by decide)
  have h44 := same 44 (by decide)
  have h46 := same 46 (by decide)
  have h47 := same 47 (by decide)
  have h48 := same 48 (by decide)
  have h49 := same 49 (by decide)
  have h50 := same 50 (by decide)
  have h51 := same 51 (by decide)
  simp only [RegisterPorts.steps, RegisterPorts.wordCode, Nat.reduceAdd,
    h2,h3,h5,h34,h35,h36,h37,h38,h40,h41,h42,h43,h44,h46,h47,h48,h49,h50,h51]

theorem imported_tokens {p : Nat} [CircuitField p] (w : Nat → ZMod p) (view : View)
    (aligned : view.time % 4 = 0) (same : ∀ i ∈ columns, w i = view.bank i) :
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken w port, writeToken UnifiedReduced.importedConstraintsTraceColumns w port)) = view.tokens := by
  have notLoad : w 28 = 0 := same 28 (by decide)
  have notStore : w 29 = 0 := same 29 (by decide)
  have highSecond : w 39 = 0 := same 39 (by decide)
  have highDest : w 45 = 0 := same 45 (by decide)
  rw [RegisterPorts.imported_steps w notLoad notStore highSecond highDest]
  exact (steps_congr w view.bank (fun i hi => same i (List.mem_append_left _ hi))).trans (steps_bank view aligned)

end Airbender.Trace.Construction.RegisterView
