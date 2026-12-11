module
public import Proven.UnifiedReduced.Standard.Profile
public import Human.Circuits.UnifiedReduced.Proth120Execution
public import Human.Helpers.Decoder.RVMachineProgram
public import Human.Helpers.UnifiedReduced.MemoryMap
public import Proven.KernelRfl

@[expose] public section
namespace Airbender.UnifiedReduced.Standard.Completeness
set_option warningAsError true
set_option maxRecDepth 32768

/-- A zero-boot RV state whose first instruction is MUL x1, x0, x0. -/
def multiplyInitial : RV.State where
  pc := 0
  regFile := fun _ => 0
  rom := fun address => if address = 0 then 0xb3 else if address = 3 then 2 else 0
  mem := fun _ => 0

theorem multiply_decodes :
    RV.decode (RV.read multiplyInitial.rom multiplyInitial.pc 4) = some (.op .mul 1 0 0) := by
  kernel_rfl

theorem multiply_executes (profile : Profile) :
    (RV.stepAt (profile.romLimbs * 65536) multiplyInitial).isSome = true := by
  cases profile <;> kernel_rfl

theorem multiply_not_unified :
    Trace.rvMachineDecoderFields .unified (.op .mul 1 0 0) = none := by kernel_rfl

theorem multiply_not_proth120 : Proth120.decoderFields (.op .mul 1 0 0) = none := by kernel_rfl

/-- Successful RV execution alone cannot supply even a decoded Proth120 row. -/
theorem multiply_no_proth120_decode (query : Vector (ZMod proth120Modulus) 9) :
    ¬ Proth120.Decoded multiplyInitial query := by
  rintro ⟨instruction, data, decoded, fields, _⟩
  rw [multiply_decodes] at decoded
  obtain rfl := Option.some.inj decoded
  rw [multiply_not_proth120] at fields
  cases fields

theorem multiply_no_proth120_row (cells : List Trace.Cell) (epoch : Nat)
    (assignment : Nat → ZMod proth120Modulus) (after : RV.State) :
    ¬ Proth120.RowInputs cells epoch assignment multiplyInitial after :=
  fun inputs => multiply_no_proth120_decode _ inputs.decoded

/-- RV permits a BLAKE-G call with equal state/message bases at the zero boot state. -/
def aliasedBlakeInitial : RV.State where
  pc := 0
  regFile := fun _ => 0
  rom := fun address => if address = 0 then 0x73 else if address = 1 then 0x10
    else if address = 2 then 0x80 else if address = 3 then 0x7c else 0
  mem := fun _ => 0

theorem aliased_blake_decodes :
    RV.decode (RV.read aliasedBlakeInitial.rom aliasedBlakeInitial.pc 4) = some (.delegate .blakeG) := by
  kernel_rfl

theorem aliased_blake_executes (profile : Profile) :
    (RV.stepAt (profile.romLimbs * 65536) aliasedBlakeInitial).isSome = true := by
  cases profile <;> kernel_rfl

theorem aliased_blake_supported :
    (Trace.rvMachineDecoderFields .unified (.delegate .blakeG)).isSome = true := by kernel_rfl

/-- The six raw RAM addresses used by G0 overlap, independently of the RAM contents. -/
def firstGAddresses : List RV.Word :=
  ((List.finRange 4).map fun i => 4 * BitVec.ofNat 32 (RV.Delegation.gIndices (0 : Fin 8) i)) ++
    [4 * BitVec.ofNat 32 (Spec.SIGMA (0 : Fin 10) 0),
     4 * BitVec.ofNat 32 (Spec.SIGMA (0 : Fin 10) 1)]

theorem aliased_blake_repeats_address : ¬ firstGAddresses.Nodup := by decide +kernel

end Airbender.UnifiedReduced.Standard.Completeness
