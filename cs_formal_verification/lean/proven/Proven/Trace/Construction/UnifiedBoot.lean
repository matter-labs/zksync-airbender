module
public import Proven.Trace.Construction.UnifiedWindows
public import Proven.Trace.Construction.FieldPath
public import Proven.Trace.Construction.CellInitial
public import Proven.Trace.RVBootSeed

@[expose] public section
namespace Airbender.Trace.Construction.UnifiedBoundary
open InitsTeardowns Arithmetic
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768

/-- The architectural reset state leaves public ROM and the input stream arbitrary. -/
structure Reset (initial : RV.State) : Prop where
  pc : initial.pc = 0
  registers : ∀ reg, initial.getReg reg = 0
  memory : ∀ address, initial.mem address = 0

theorem zero_read {initial : RV.State} (reset : Reset initial) (cell : Cell) (aligned : cell.Aligned) :
    cell.readRV initial = some 0 := by
  cases cell with
  | register reg => simpa only [Cell.readRV] using congrArg some (reset.registers reg)
  | ram address =>
    have readable : RV.readable address 4 := Trace.Proofs.readable_of_aligned aligned
    simp [Cell.readRV,readable,RV.read,reset.memory]

theorem initial_tokens {initial : RV.State} (reset : Reset initial) :
    cells.map (token (TimedMemory.nativeImage (p := babyBearModulus) (CellInitial.initialImage initial))) =
      ROMView.nativeBootImage cells := by
  apply List.map_congr_left
  intro cell member
  simp only [token,TimedMemory.nativeImage,CellInitial.initialImage,
    zero_read reset cell (cells_aligned cell member),Option.getD_some]
  rfl

theorem initial_image {initial : RV.State} (reset : Reset initial) :
    initialImageRV (p := babyBearModulus) initial cells = some (ROMView.nativeBootImage cells) := by
  rw [← initial_tokens reset]
  exact CellInitial.initial_image cells initial cells_aligned

theorem seed_image (image : Image babyBearModulus) :
    registerSeeds ++ (instances image).flatMap Witness.initTokens = ROMView.nativeBootImage cells := by
  have windows := ((InitsTeardowns.Proofs.claims (layout := unifiedLayout) ⟨rfl,Or.inl rfl⟩).bootImage
    (instances image) (checked image)).2
  rw [windows,top_bits]
  simp only [cells,registerSeeds,ROMView.nativeBootImage,List.map_append]

def trace (initial after : RV.State) (last : TimedMemory.Image) (finalTime : Nat)
    (rows : List (Row babyBearModulus UnifiedFamily)) : UnifiedTrace babyBearModulus where
  rows := rows
  rom := UnifiedReduced.Setup.tableWith (ROM.wordsRV initial)
  initial := PCState.boundary 0 (4,0)
  terminal := PCState.boundary after.pc (Clock.encode finalTime)
  initialMemory := ROMView.nativeBootImage cells
  terminalMemory := cells.map (token (TimedMemory.nativeImage last))

/-- Public boot, every terminal token and typed state closure are constructed
    from reset and the computed architectural execution path. -/
theorem boot_of_states {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)}
    (reset : Reset initial)
    (states : (PCState.boundary initial.pc (Clock.encode (p := babyBearModulus) 4)::rows.map Row.finish).Perm
      (PCState.boundary after.pc (Clock.encode finalTime)::rows.map Row.start))
    (fits : finalTime < 524288*524288)
    (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program) :
    Machine.BootInputs .unified (trace initial after last finalTime rows) initial cells program unifiedLayout
      (instances (TimedMemory.nativeImage last)) := by
  refine {
    distinct := cells_distinct
    aligned := cells_aligned
    pc := reset.pc
    registersZero := fun reg => zero_read reset (.register reg) trivial
    programImage := ⟨addresses,publicImage⟩
    topBits := checked _
    seeds := (seed_image _).symm
    teardowns := ?_
    domain := domain _
    image := initial_image reset
    initialBoundary := rfl
    stateClosure := ?_ }
  · refine ⟨registerCells.map (token (TimedMemory.nativeImage last)),?_,?_⟩
    · simpa only [List.map_map,Function.comp_def,token] using List.Perm.refl (registerCells.map Cell.addressCode)
    · change cells.map (token (TimedMemory.nativeImage last)) = _
      rw [cells,List.map_append,terminal_image]
  · let terminal : VerifierBoundary.Endpoint :=
      ⟨after.pc,(BitVec.ofNat 32 (finalTime % 524288),BitVec.ofNat 32 (finalTime / 524288))⟩
    have low : finalTime % 524288 < 4294967296 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have high : finalTime / 524288 < 4294967296 := by omega
    have endpoint : terminal.encode (p := babyBearModulus) = PCState.boundary after.pc (Clock.encode finalTime) := by
      simp only [terminal,VerifierBoundary.Endpoint.encode,Clock.encode,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt high]
    refine ⟨terminal,rfl,?_⟩
    change (PCState.boundary 0 (4,0) :: rows.map Row.finish).Perm (terminal.encode :: rows.map Row.start)
    rw [endpoint]
    rw [reset.pc] at states
    exact states


theorem boot {initial after : RV.State} {last : TimedMemory.Image} {finalTime : Nat}
    {rows : List (Row babyBearModulus UnifiedFamily)}
    (reset : Reset initial)
    (path : FieldRow.Path .babyBear cells initial (CellInitial.initialImage initial) 4 rows after last finalTime)
    (fits : finalTime < 524288*524288)
    (addresses : List (BitVec 32)) (program : List RVMachineProgramEntry)
    (publicImage : rvMachineProgramImage .unified initial addresses = some program) :
    Machine.BootInputs .unified (trace initial after last finalTime rows) initial cells program unifiedLayout
      (instances (TimedMemory.nativeImage last)) := by
  exact boot_of_states reset path.states fits addresses program publicImage

end Airbender.Trace.Construction.UnifiedBoundary
