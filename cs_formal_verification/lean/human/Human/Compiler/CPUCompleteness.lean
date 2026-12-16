module
public import Human.Helpers.UnifiedReduced.MemoryMap
public import Human.Helpers.Delegation.MixedMemory
public import Human.Compiler.NativePublicSetup
public import Human.Circuits.AddSub.RowInput
public import Human.Circuits.AddSub.Modular.Model

@[expose] public section
namespace Airbender.Compiler.CPUCompleteness
open Trace Arithmetic NativeArithmetic
set_option autoImplicit false

abbrev clock : Nat → F × F := Trace.clock

def wordCode (value : BitVec 32) : Nat := Nat.pair (value.toNat%65536) (value.toNat/65536)

def token (cell : Cell) (time : Nat) (value : BitVec 32) : MemoryToken babyBearModulus :=
  ⟨cell.addressCode,clock time,wordCode value⟩

/-- Earlier read-only ports refresh the predecessor clock of an aliased cell. -/
def previous (history : Cell → Nat) (time : Nat) (ports : Fin 3 → Cell) : Fin 3 → Nat :=
  ![history (ports 0),if ports 1 = ports 0 then time else history (ports 1),
    if ports 2 = ports 1 then time+1 else if ports 2 = ports 0 then time else history (ports 2)]

def steps (before : RV.State) (history : Cell → Nat) (time : Nat) (ports : Fin 3 → Cell)
    (value : BitVec 32) : List (MemoryToken babyBearModulus × MemoryToken babyBearModulus) :=
  let read (i : Fin 3) := ((ports i).readRV before).getD 0
  [(token (ports 0) (previous history time ports 0) (read 0),token (ports 0) time (read 0)),
   (token (ports 1) (previous history time ports 1) (read 1),token (ports 1) (time+1) (read 1)),
   (token (ports 2) (previous history time ports 2) (read 2),token (ports 2) (time+2) value)]

structure Inputs (instruction : RV.Instr) (before after : RV.State) (time : Nat) (history : Cell → Nat) : Prop where
  clock : time%4 = 0
  capacity : time+4 < Trace.timestampBase*Trace.timestampBase
  history : ∀ cell, history cell < time
  fetched : RV.decode (RV.read before.rom before.pc 4) = some instruction
  stepped : RV.stepAt RV.ROM_END before = some after

/-- Native equations, placements and exact lookup matching come from the
    certificate. This relation binds its three physical ports to a successful
    architectural step, including repeated registers and the external stream. -/
structure Realizes (family : PooledFamily) (instruction : RV.Instr) (before after : RV.State)
    (time : Nat) (history : Cell → Nat) (entry : RVMachineProgramEntry)
    (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])) : Prop where
  built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry
  selected : entry.data.family = .pooled family
  family : native.row.family = family
  start : native.row.start = PCState.boundary before.pc (clock time)
  finish : native.row.finish = PCState.boundary after.pc (clock (time+4))
  ports : ∃ first : RV.Reg, ∃ second third : Cell, ∃ value : BitVec 32, ∃ updated : RV.State,
    native.row.memorySteps = steps before history time ![.register first,second,third] value ∧
    Cell.applyRV third value before = some updated ∧
    RV.Same after {updated with pc := after.pc,input := before.input.drop instruction.readsInput.toNat}


def arithmeticInstruction (op : Reference.RiscV.Opcode) (rd rs1 rs2 : RV.Reg) (immediate : BitVec 32) : RV.Instr :=
  match op with
  | .add => .op .add rd rs1 rs2 | .addi => .opImm .add rd rs1 immediate
  | .sub => .op .sub rd rs1 rs2 | .lui => .lui rd immediate | .auipc => .auipc rd immediate

def AddSubArithmeticCompletenessClaim : Prop :=
  ∀ op rd rs1 rs2 immediate, ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (arithmeticInstruction op rd rs1 rs2 immediate) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .addSub (arithmeticInstruction op rd rs1 rs2 immediate) before after time history entry native

def AddSubModularCompletenessClaim : Prop :=
  ∀ op : Airbender.AddSub.Modular.Opcode, ∀ rd rs1 rs2, ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (.mop op.rvOp rd rs1 rs2) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .addSub (.mop op.rvOp rd rs1 rs2) before after time history entry native

def AddSubInputCompletenessClaim : Prop :=
  ∀ rd : RV.Reg, rd ≠ 0 → ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (.inputRead rd) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .addSub (.inputRead rd) before after time history entry native

def nopData : RVMachineDecoderData := ⟨.pooled .addSub,0,0,0,⟨0,0⟩,1,0⟩

/-- Every actual unrolled NOP projection, including discarded M/subword
    destinations and input writes, constructs an active native row. -/
def AddSubDiscardCompletenessClaim : Prop :=
  ∀ instruction, rvMachineDecoderFields .unrolledFullUnsigned instruction = some nopData →
    ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs instruction before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .addSub instruction before after time history entry native

/-- A delegation CPU row retires the request and refreshes x0. Its worker
    execution is covered by the separate worker completeness claims. -/
structure CallerRealizes (kind : RV.DelegationKind) (before : RV.State) (time : Nat) (history : Cell → Nat)
    (entry : RVMachineProgramEntry)
    (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])) : Prop where
  built : rvMachineProgramEntryWith .unrolledFullUnsigned before before.pc = some entry
  family : native.row.family = .addSub
  selected : Delegation.Requests.Selected native.row.assignment
  request : Delegation.Requests.caller native.row.assignment = ⟨kind.csr.toNat,clock (time+1)⟩
  start : native.row.start = PCState.boundary before.pc (clock time)
  finish : native.row.finish = PCState.boundary (before.pc+4) (clock (time+4))
  memory : (Delegation.Caller.machinePorts native.row).toList.map (fun port =>
      (readToken native.row.assignment port,writeToken native.row.columns native.row.assignment port)) =
    [(token (.register 0) (history (.register 0)) 0,token (.register 0) time 0),
     (token (.register 0) time 0,token (.register 0) (time+2) 0)]

def AddSubCallerCompletenessClaim : Prop :=
  ∀ kind, RVMachineConfig.unrolledFullUnsigned.admitsDelegation kind = true →
    ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (.delegate kind) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        CallerRealizes kind before time history entry native

def AddSubArithmeticCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Inputs (arithmeticInstruction .add 9 6 7 0) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 6 = 4294967295 ∧ before.getReg 7 = 4294967295 ∧
    after.getReg 9 = 4294967294 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .addSub (arithmeticInstruction .add 9 6 7 0) before after 524284 (fun _ => 0) entry native

def AddSubModularCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Inputs (.mop (Airbender.AddSub.Modular.Opcode.rvOp .mul) 3 1 2) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 1 = 1 ∧ before.getReg 2 = 1 ∧ after.getReg 3 = 943718400 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .addSub (.mop (Airbender.AddSub.Modular.Opcode.rvOp .mul) 3 1 2) before after 524284 (fun _ => 0) entry native

def AddSubInputCompletenessSatisfiableClaim : Prop :=
  ∃ before after, (9 : RV.Reg) ≠ 0 ∧ Inputs (.inputRead 9) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.input = [7,11,13] ∧ after.input = [11,13] ∧ after.getReg 9 = 7 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .addSub (.inputRead 9) before after 524284 (fun _ => 0) entry native

def AddSubDiscardCompletenessSatisfiableClaim : Prop :=
  ∃ instruction before after,
    rvMachineDecoderFields .unrolledFullUnsigned instruction = some nopData ∧
    Inputs instruction before after 524284 (fun _ => 0) ∧ instruction = .op .mul 0 1 2 ∧ before.pc = 65532 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .addSub instruction before after 524284 (fun _ => 0) entry native

def AddSubCallerCompletenessSatisfiableClaim : Prop :=
  ∃ before after, RVMachineConfig.unrolledFullUnsigned.admitsDelegation .bigint = true ∧
    Inputs (.delegate .bigint) before after 524284 (fun _ => 0) ∧ before.pc = 65532 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      CallerRealizes .bigint before 524284 (fun _ => 0) entry native

def WordLoadCompletenessClaim : Prop :=
  ∀ (rd rs1 : RV.Reg) (offset : BitVec 32), rd ≠ 0 →
    ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (.load 4 true rd rs1 offset) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .wordMemory (.load 4 true rd rs1 offset) before after time history entry native

def WordStoreCompletenessClaim : Prop :=
  ∀ (rs2 rs1 : RV.Reg) (offset : BitVec 32) (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (.store 4 rs2 rs1 offset) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .wordMemory (.store 4 rs2 rs1 offset) before after time history entry native

def WordLoadCompletenessSatisfiableClaim : Prop :=
  ∃ before after, (3 : RV.Reg) ≠ 0 ∧ Inputs (.load 4 true 3 1 0) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ RV.read before.rom 0 4 = 3735928559 ∧ RV.read before.mem 0 4 = 305419896 ∧
    after.getReg 3 = 3735928559 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .wordMemory (.load 4 true 3 1 0) before after 524284 (fun _ => 0) entry native

def WordStoreCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Inputs (.store 4 2 1 0) before after 524284 (fun _ => 0) ∧ before.pc = 65532 ∧
    before.getReg 1 = 4194304 ∧ RV.read before.mem 4194304 4 = 1432778632 ∧
    RV.read after.mem 4194304 4 = 270544960 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .wordMemory (.store 4 2 1 0) before after 524284 (fun _ => 0) entry native

def jumpInstruction (indirect : Bool) (rd rs1 : RV.Reg) (offset : BitVec 32) : RV.Instr :=
  if indirect then .jalr rd rs1 offset else .jal rd offset

def comparisonInstruction (unsigned immediate : Bool) (rd rs1 rs2 : RV.Reg) (value : BitVec 32) : RV.Instr :=
  if immediate then .opImm (if unsigned then .sltu else .slt) rd rs1 value
  else .op (if unsigned then .sltu else .slt) rd rs1 rs2

def JumpCompletenessClaim : Prop :=
  ∀ (indirect : Bool) (rd rs1 : RV.Reg) (offset : BitVec 32), ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (jumpInstruction indirect rd rs1 offset) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .jumpBranchSlt (jumpInstruction indirect rd rs1 offset) before after time history entry native

def BranchCompletenessClaim : Prop :=
  ∀ (condition : RV.Cond) (rs1 rs2 : RV.Reg) (offset : BitVec 32), ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (.branch condition rs1 rs2 offset) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .jumpBranchSlt (.branch condition rs1 rs2 offset) before after time history entry native

def ComparisonCompletenessClaim : Prop :=
  ∀ (unsigned immediate : Bool) (rd rs1 rs2 : RV.Reg) (value : BitVec 32), rd ≠ 0 → ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs (comparisonInstruction unsigned immediate rd rs1 rs2 value) before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .jumpBranchSlt (comparisonInstruction unsigned immediate rd rs1 rs2 value) before after time history entry native

def JumpCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Inputs (jumpInstruction true 0 1 3) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 1 = 65570 ∧ after.pc = 65572 ∧ after.getReg 0 = 0 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .jumpBranchSlt (jumpInstruction true 0 1 3) before after 524284 (fun _ => 0) entry native

def BranchCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Inputs (.branch .lt 1 2 8) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 1 = 4294967295 ∧ before.getReg 2 = 1 ∧ after.pc = 65540 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .jumpBranchSlt (.branch .lt 1 2 8) before after 524284 (fun _ => 0) entry native

def ComparisonCompletenessSatisfiableClaim : Prop :=
  ∃ before after, (3 : RV.Reg) ≠ 0 ∧ Inputs (comparisonInstruction false true 3 1 0 1) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 1 = 4294967295 ∧ after.getReg 3 = 1 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .jumpBranchSlt (comparisonInstruction false true 3 1 0 1) before after 524284 (fun _ => 0) entry native

/-- Selection uses the actual full-unsigned program decoder, including x0 preprocessing. -/
def Selected (family : PooledFamily) (instruction : RV.Instr) : Prop :=
  ∃ data, rvMachineDecoderFields .unrolledFullUnsigned instruction = some data ∧ data.family = .pooled family

def ShiftBinopCompletenessClaim : Prop :=
  ∀ instruction, Selected .shiftBinop instruction →
    ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs instruction before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .shiftBinop instruction before after time history entry native

def ShiftBinopCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Selected .shiftBinop (.opImm .xor 3 1 4294967295) ∧
    Inputs (.opImm .xor 3 1 4294967295) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 1 = 305419896 ∧ after.getReg 3 = 3989547399 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .shiftBinop (.opImm .xor 3 1 4294967295) before after 524284 (fun _ => 0) entry native

def SubwordMemoryCompletenessClaim : Prop :=
  ∀ instruction, Selected .subwordMemory instruction →
    ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs instruction before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .subwordMemory instruction before after time history entry native

def SubwordMemoryCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Selected .subwordMemory (.store 1 2 1 0) ∧
    Inputs (.store 1 2 1 0) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 1 = 4194307 ∧ before.getReg 2 = 2309737967 ∧
    RV.read before.mem 4194304 4 = 270544960 ∧ RV.read after.mem 4194304 4 = 4011864128 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .subwordMemory (.store 1 2 1 0) before after 524284 (fun _ => 0) entry native

def MulDivCompletenessClaim : Prop :=
  ∀ instruction, Selected .mulDiv instruction →
    ∀ (before after : RV.State) (time : Nat) (history : Cell → Nat),
    Inputs instruction before after time history →
      ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
        Realizes .mulDiv instruction before after time history entry native

def MulDivCompletenessSatisfiableClaim : Prop :=
  ∃ before after, Selected .mulDiv (.op .mulhu 3 1 2) ∧
    Inputs (.op .mulhu 3 1 2) before after 524284 (fun _ => 0) ∧
    before.pc = 65532 ∧ before.getReg 1 = 4294967295 ∧ before.getReg 2 = 4294967295 ∧ after.getReg 3 = 4294967294 ∧
    ∃ (entry : RVMachineProgramEntry) (native : ProgramLogicalRowCertificate (NativePublicSetup.rows before [entry])),
      Realizes .mulDiv (.op .mulhu 3 1 2) before after 524284 (fun _ => 0) entry native

end Airbender.Compiler.CPUCompleteness
