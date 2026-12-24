module
public import Proven.UnifiedReduced.Standard.Construction.CSR.Completeness
public import Proven.UnifiedReduced.Standard.Construction.Nop.Row
public import Human.Circuits.UnifiedReduced.Proth120Input
public import Human.Trace.UnifiedReduced.Proth120NativeTrace
import all Mathlib.Data.List.Sort

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Construction.CSR
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

def instruction (read : Bool) (r : RV.Reg) : RV.Instr := if read then .inputRead r else .inputWrite r

def parameters (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (read : Bool) (r : RV.Reg) :
    Modular.FrameConstruction.Parameters := Modular.FrameConstruction.parameters before time previous (if read then r else 0) 0 0

def arguments (before : RV.State) (r : RV.Reg) (response : BitVec 32) : Arguments := ⟨before.getReg r, response⟩

def logical (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (read : Bool) (r : RV.Reg) (response : BitVec 32) :
    Nat → ZMod proth120Modulus :=
  if read then assignment .proth120 (parameters before time previous read r) (arguments before r response)
  else (parameters before time previous read r).frame.apply Nop.assignment

theorem read_flag (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (read : Bool) (r : RV.Reg) (response : BitVec 32) :
    Proth120.isRead (⟨.machine, logical before time previous read r response⟩ : Trace.Row proth120Modulus Proth120.Kind) = read := by
  cases read <;> kernel_rfl

theorem decoded (before : RV.State) (time : Nat) (previous : Fin 3 → Nat) (read : Bool) (r : RV.Reg) (response : BitVec 32)
    (nonzero : r ≠ 0) (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction read r)) :
    Proth120.CSRDecoded before (Trace.nativeDecoderQuery Proth120.importedConstraintsTraceColumns
      Proth120.importedConstraintsDecoderColumns (logical before time previous read r response)) read := by
  refine ⟨r, nonzero, fetched, ?_⟩
  cases read <;> kernel_rfl

theorem decoder_mask (before : RV.State) (read : Bool) (v : Vector (ZMod proth120Modulus) 9)
    (member : Proth120.CSRDecoded before v read) : v[8] ≠ 0 := by
  obtain ⟨r, _, _, query⟩ := member
  rw [query]
  cases read
  · change (1 : ZMod proth120Modulus) ≠ 0
    decide +kernel
  · change (256 : ZMod proth120Modulus) ≠ 0
    decide +kernel

/-- All actual native gates and 29 queries for a CSR read or write. The
    independent input-response premise is retained by the execution layer. -/
theorem native_row_exists (before : RV.State) (time : Nat) (previous : Fin 3 → Nat)
    (read : Bool) (r : RV.Reg) (response : BitVec 32) (nonzero : r ≠ 0)
    (pcFits : before.pc.toNat + 4 < 4294967296)
    (aligned : time % 4 = 0) (fits : time + 4 < 524288 * 524288) (earlier : ∀ i, previous i < time + i.val)
    (fetched : RV.decode (RV.read before.rom before.pc 4) = some (instruction read r)) :
    ∃ (rows : Proth120.PublicLookupRows (Proth120.tableWith (Trace.ROM.wordsRV before))
        (fun v => Proth120.CSRDecoded before v read)) (physical : GKRAddress → ZMod proth120Modulus),
      Proth120.NativeArithmetic physical (logical before time previous read r response) ∧
      Proth120.NativeLookupsMatched rows.generic physical := by
  let rows := Proth120.Completeness.publicRows (Proth120.tableWith (Trace.ROM.wordsRV before))
    (fun v => Proth120.CSRDecoded before v read) (Modular.FrameConstruction.setup_tag _)
    (decoder_mask before read)
  refine ⟨rows, ?_⟩
  apply Proth120.Completeness.row (Proth120.Completeness.publicRows_complete _ _ _ _)
  · cases read
    · exact Nop.source_holds (parameters before time previous false r) pcFits aligned fits earlier
        .proth120 (Trace.ROM.wordsRV before)
    · exact source_holds (parameters before time previous true r) pcFits aligned fits earlier
        .proth120 (arguments before r response) (Trace.ROM.wordsRV before)
  · intro _
    exact decoded before time previous read r response nonzero fetched

end Airbender.UnifiedReduced.Standard.Construction.CSR
