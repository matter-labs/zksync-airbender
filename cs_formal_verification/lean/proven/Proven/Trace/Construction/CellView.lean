module
public import Proven.Trace.Construction.CellPorts
public import Proven.Trace.Construction.RegisterView
public import Proven.Trace.Construction.CellSchedule

@[expose] public section
namespace Airbender.Trace.Construction.CellView
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def space : Cell → Nat | .register _ => 0 | .ram _ => 1
def low : Cell → Nat | .register reg => reg.toNat | .ram addr => addr.toNat % 65536
def high : Cell → Nat | .register _ => 0 | .ram addr => addr.toNat / 65536

structure View where
  time : Nat
  first : RV.Reg
  second : Cell
  third : Cell
  previous : Fin 3 → Nat
  reads : Fin 3 → BitVec 32
  output : BitVec 32

def View.ports (view : View) : Fin 3 → Cell := ![.register view.first, view.second, view.third]

def View.bank {p : Nat} (view : View) : Nat → ZMod p
  | 2 => (view.time % 524288 : Nat) | 3 => (view.time / 524288 : Nat)
  | 5 => view.first.toNat
  | 28 => space view.second | 29 => space view.third
  | 38 => low view.second | 39 => high view.second
  | 44 => low view.third | 45 => high view.third
  | 34 => (view.previous 0 % 524288 : Nat) | 35 => (view.previous 0 / 524288 : Nat)
  | 40 => (view.previous 1 % 524288 : Nat) | 41 => (view.previous 1 / 524288 : Nat)
  | 46 => (view.previous 2 % 524288 : Nat) | 47 => (view.previous 2 / 524288 : Nat)
  | 36 => ((view.reads 0).toNat % 65536 : Nat) | 37 => ((view.reads 0).toNat / 65536 : Nat)
  | 42 => ((view.reads 1).toNat % 65536 : Nat) | 43 => ((view.reads 1).toNat / 65536 : Nat)
  | 48 => ((view.reads 2).toNat % 65536 : Nat) | 49 => ((view.reads 2).toNat / 65536 : Nat)
  | 50 => (view.output.toNat % 65536 : Nat) | 51 => (view.output.toNat / 65536 : Nat)
  | _ => 0

def View.tokens {p : Nat} (view : View) : List (MemoryToken p × MemoryToken p) :=
  [(⟨(view.ports 0).addressCode, Clock.encode (view.previous 0), Registers.code (view.reads 0)⟩,
    ⟨(view.ports 0).addressCode, Clock.encode view.time, Registers.code (view.reads 0)⟩),
   (⟨(view.ports 1).addressCode, Clock.encode (view.previous 1), Registers.code (view.reads 1)⟩,
    ⟨(view.ports 1).addressCode, Clock.encode (view.time + 1), Registers.code (view.reads 1)⟩),
   (⟨(view.ports 2).addressCode, Clock.encode (view.previous 2), Registers.code (view.reads 2)⟩,
    ⟨(view.ports 2).addressCode, Clock.encode (view.time + 2), Registers.code view.output⟩)]

theorem space_val {p : Nat} [CircuitField p] (cell : Cell) : ((space cell : Nat) : ZMod p).val = space cell := by
  apply ZMod.val_natCast_of_lt
  cases cell
  · exact lt_trans (by decide : 0 < 2^30) CircuitField.limbCapacity
  · exact lt_trans (by decide : 1 < 2^30) CircuitField.limbCapacity

theorem low_val {p : Nat} [CircuitField p] (cell : Cell) : ((low cell : Nat) : ZMod p).val = low cell := by
  cases cell
  · exact RegisterView.register_val _
  · exact RegisterView.low_val _

theorem high_val {p : Nat} [CircuitField p] (cell : Cell) : ((high cell : Nat) : ZMod p).val = high cell := by
  cases cell
  · simp [high]
  · exact RegisterView.high_val _

theorem address_code (cell : Cell) : Nat.pair (space cell) (Nat.pair (low cell) (high cell)) = cell.addressCode := by
  cases cell <;> rfl

theorem steps_bank {p : Nat} [CircuitField p] (view : View) (aligned : view.time % 4 = 0) :
    CellPorts.steps (view.bank (p := p)) = view.tokens := by
  have one := Clock.access_no_carry view.time 1 aligned (by decide)
  have two := Clock.access_no_carry view.time 2 aligned (by decide)
  dsimp only [CellPorts.steps, CellPorts.wordCode, RegisterPorts.wordCode, CellPorts.address, View.bank, View.tokens]
  simp only [space_val, low_val, high_val, RegisterView.register_val, RegisterView.low_val, RegisterView.high_val]
  simp [address_code, View.ports, Cell.addressCode, RegisterPorts.address, Registers.code,
    Arithmetic.Word.ofBitVec, Arithmetic.limbBase, Clock.encode, one.1, one.2, two.1, two.2, Nat.cast_add]

abbrev columns := RegisterView.columns

theorem steps_congr {p : Nat} (left right : Nat → ZMod p)
    (same : ∀ i ∈ columns, left i = right i) : CellPorts.steps left = CellPorts.steps right := by
  have h2 := same 2 (by decide)
  have h3 := same 3 (by decide)
  have h5 := same 5 (by decide)
  have h28 := same 28 (by decide)
  have h29 := same 29 (by decide)
  have h34 := same 34 (by decide)
  have h35 := same 35 (by decide)
  have h36 := same 36 (by decide)
  have h37 := same 37 (by decide)
  have h38 := same 38 (by decide)
  have h39 := same 39 (by decide)
  have h40 := same 40 (by decide)
  have h41 := same 41 (by decide)
  have h42 := same 42 (by decide)
  have h43 := same 43 (by decide)
  have h44 := same 44 (by decide)
  have h45 := same 45 (by decide)
  have h46 := same 46 (by decide)
  have h47 := same 47 (by decide)
  have h48 := same 48 (by decide)
  have h49 := same 49 (by decide)
  have h50 := same 50 (by decide)
  have h51 := same 51 (by decide)
  simp only [CellPorts.steps, CellPorts.wordCode, RegisterPorts.wordCode, CellPorts.address, Nat.reduceAdd,
    h2,h3,h5,h28,h29,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51]

theorem imported_tokens {p : Nat} [CircuitField p] (w : Nat → ZMod p) (view : View)
    (aligned : view.time % 4 = 0) (same : ∀ i ∈ columns, w i = view.bank i) :
    (UnifiedReduced.importedConstraintsMemoryPorts.toList.map fun port =>
      (readToken w port, writeToken UnifiedReduced.importedConstraintsTraceColumns w port)) = view.tokens := by
  rw [CellPorts.imported_steps]
  exact (steps_congr w view.bank same).trans (steps_bank view aligned)

end Airbender.Trace.Construction.CellView
