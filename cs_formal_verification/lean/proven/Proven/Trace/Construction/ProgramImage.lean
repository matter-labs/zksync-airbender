module
public import Proven.Trace.Machine.Program
public import Proven.Trace.Construction.Execution

@[expose] public section
namespace Airbender.Trace.Construction.ProgramImage
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-- The deterministic ROM entry builder retains the requested PC. -/
theorem entry_pc {config : RVMachineConfig} {initial : RV.State} {pc : BitVec 32}
    {entry : RVMachineProgramEntry} (built : rvMachineProgramEntryWith config initial pc = some entry) :
    entry.pc = pc := by
  unfold rvMachineProgramEntryWith at built
  split at built
  · cases built
  cases decoded : RV.decode (RV.read initial.rom pc 4) with
  | none => simp [decoded] at built
  | some instruction =>
    cases fields : rvMachineDecoderFields config instruction with
    | none => simp [decoded, fields] at built
    | some data =>
      simp only [decoded, fields, bind, Option.bind, pure, Option.some.injEq] at built
      subst built
      rfl

/-- Every image member is reconstructed from its own PC and the initial ROM. -/
theorem entry_build {config : RVMachineConfig} {initial : RV.State} {addresses : List (BitVec 32)}
    {program : List RVMachineProgramEntry} (image : rvMachineProgramImage config initial addresses = some program)
    (entry : RVMachineProgramEntry) (member : entry ∈ program) :
    rvMachineProgramEntryWith config initial entry.pc = some entry := by
  simp only [rvMachineProgramImage, Option.some.injEq] at image
  subst program
  obtain ⟨pc, _, built⟩ := List.mem_filterMap.mp member
  rw [entry_pc built]
  exact built

private theorem find_unique (program : List RVMachineProgramEntry) (entry : RVMachineProgramEntry)
    (member : entry ∈ program)
    (unique : ∀ other ∈ program, other.pc.toNat = entry.pc.toNat → other = entry) :
    program.find? (fun other => other.pc.toNat == entry.pc.toNat) = some entry := by
  induction program with
  | nil => cases member
  | cons head tail ih =>
    by_cases same : head.pc.toNat = entry.pc.toNat
    · have equal := unique head (List.mem_cons_self) same
      subst head
      simp
    · have boolean : (head.pc.toNat == entry.pc.toNat) = false := by simp [same]
      have present : entry ∈ tail := by
        rcases List.mem_cons.mp member with equal | present
        · exact False.elim (same (congrArg (fun e : RVMachineProgramEntry => e.pc.toNat) equal.symm))
        · exact present
      simpa only [List.find?_cons, boolean, Bool.false_eq_true, ↓reduceIte] using
        ih present (fun other hm eq => unique other (List.mem_cons_of_mem _ hm) eq)

/-- A public ROM image resolves every one of its entries at its actual aligned
    decoder slot, even if the supplied address list repeats PCs. -/
theorem slot {config : RVMachineConfig} {initial : RV.State} {addresses : List (BitVec 32)}
    {program : List RVMachineProgramEntry} (image : rvMachineProgramImage config initial addresses = some program)
    (entry : RVMachineProgramEntry) (member : entry ∈ program) :
    rvMachineProgramSlot program (entry.pc.toNat / 4) = some entry := by
  have fetched := Machine.Proofs.machine_entry_fetch image entry member
  have address : 4 * (entry.pc.toNat / 4) = entry.pc.toNat := by omega
  simp only [rvMachineProgramSlot, address, Machine.Proofs.machine_program_index_lookup]
  apply find_unique program entry member
  intro other hm same
  have otherBuilt := entry_build image other hm
  have built := entry_build image entry member
  have pc := BitVec.eq_of_toNat_eq same
  rw [pc] at otherBuilt
  exact Option.some.inj (otherBuilt.symm.trans built)

/-- Exactly the aligned ROM addresses visited by the execution are included.
    Enumerating ROM slots bounds program capacity independently of loop count. -/
def addresses (visited : List (BitVec 32)) : List (BitVec 32) :=
  ((List.range 1048576).map fun i => BitVec.ofNat 32 (4*i)).filter visited.contains

def program (initial : RV.State) (visited : List (BitVec 32)) : List RVMachineProgramEntry :=
  (addresses visited).filterMap (rvMachineProgramEntryWith .unified initial)

theorem image (initial : RV.State) (visited : List (BitVec 32)) :
    rvMachineProgramImage .unified initial (addresses visited) = some (program initial visited) := rfl

theorem capacity (initial : RV.State) (visited : List (BitVec 32)) :
    (program initial visited).length ≤ 1048576 := by
  calc
    (program initial visited).length ≤ (addresses visited).length := List.length_filterMap_le _ _
    _ ≤ ((List.range 1048576).map fun i => BitVec.ofNat 32 (4*i)).length := List.length_filter_le _ _
    _ = 1048576 := by simp

theorem address_mem (visited : List (BitVec 32)) (pc : BitVec 32) (present : pc ∈ visited)
    (bounded : pc.toNat < 4194304) (aligned : pc.toNat % 4 = 0) : pc ∈ addresses visited := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_map.mpr
    refine ⟨pc.toNat / 4, List.mem_range.mpr (by omega), ?_⟩
    apply BitVec.eq_of_toNat_eq
    change (4 * (pc.toNat / 4)) % 4294967296 = pc.toNat
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact List.contains_iff_mem.mpr present

end Airbender.Trace.Construction.ProgramImage
