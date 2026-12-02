# Unified reduced circuit review

This directory describes the local witness slices of the unified reduced-machine
artifact: arithmetic, control, binary/shift, memory and selected project-custom
operations or caller requests. The artifact and decoder name the native selectors and the observable
word/state effects against the relevant reference (our RV32 spec, or Clean's). Complete execution and
composition statements are kept in the unified Trace directory.

## Checked results

The [unified execution claims](../../Trace/UnifiedReduced/RVTheorems.lean) prove
the admitted standard and TRIADD/XORROT instructions retire in history-derived
order to native terminal PC/cells, with public ROM bytes and derived reads/bounds.
Those conclusions use the exact declared registry and public boot inputs.
Caller cycles and selected hash windows have separate claims; full mixed caller
retirement and control validity are not implied by local selector mappings.

[Artifact](Artifact.lean) and [Decoder](Decoder.lean) identify the unified columns, selectors and modeled setup.

The unified slices (control, jumps, binary operations, shifts, word memory,
ROM, TRIADD, XORROT) are described by the artifact, decoder and setup; the
[delegation callers](Delegation.lean) have their own module. Standard
instructions and the custom operations are both `RV.step` clauses of our spec
([RV32.lean](../../ISA/RV32.lean)).

Follow [shared row context](../../Helpers/Context/README.md),
[decoding](../../Helpers/Decoder/README.md) and [memory history](../../Helpers/Memory/README.md)
only where the model requires them. Per-row reads and bounds are derived from
accepted initialized history. Field minima and inverse conditions are those of
the selected theorem; artifact/import and modeled-table fidelity remain explicit.

[Unified shared context](../../Helpers/UnifiedReduced/README.md) binds public
initialization, current fetch and matched worker histories.
[Unified trace review](../../Trace/UnifiedReduced/README.md) owns mixed retirement,
caller cycles and selected hash windows. Those claims have different registries
and do not close full custom-CSR ABI or inactive-padding obligations.

## Field instances

The unified CPU uses a single checked instruction proof for the BabyBear and Proth120 layouts.
The host field supplies the Montgomery decoding and the byte and clock inverses. The layout
supplies the ROM boundary, lookup columns and modular constraints. Lean checks the shared
operation list against both imports. The wrap also checks two quotient limbs in its modular
path. [Field parameters](../../Helpers/Core/CircuitField.lean) · [Operation lists](../../../../proven/Proven/UnifiedReduced/Standard/Artifact.lean)

Both native execution instances reach the same RV32 terminal-state specification under their
respective ROM maps. BabyBear can dispatch workers. The wrap executes a single unified CPU
circuit. Upstream currently provides the other CPU and worker circuit artifacts in BabyBear.
[Native execution theorem](../../../../proven/Proven/UnifiedReduced/Standard/Execution.lean)

The shared completeness property also has native arithmetic instances for both layouts:
[BabyBear](../../../../proven/Proven/Compiler/UnifiedArithmeticCompleteness.lean) extends a satisfying
source assignment, and [Proth120](../../../../proven/Proven/Compiler/Proth120NativeCompleteness.lean)
constructs physical wires from the structured equations. The
[Proth120 row constructor](../../../../proven/Proven/Compiler/Proth120RowCompleteness.lean)
also covers all 29 native range, pooled, clock, and decoder queries, given their structured
memberships and a complete public table interpretation. The public relation can be constructed
from the setup and decoder when their discriminators are disjoint.
[Modular quotient construction](../../../../proven/Proven/UnifiedReduced/Modular/Construction.lean)
starts with arbitrary RV32 operands and proves the guest output, quotient equations, and native bit bounds.
[Constructive modular rows](../../../../proven/Proven/UnifiedReduced/Modular/Completeness.lean)
satisfy every source equation, range, pooled lookup, and clock query in both layouts, retaining
arbitrary RV32 operands and the guest result. These rows use PC zero, clock four, and registers 1, 2, 3.
[Native construction](../../../../proven/Proven/UnifiedReduced/Modular/NativeCompleteness.lean)
extends them into the actual scalar gates of both captures. For Proth120 it also constructs exact native
lookup operands from public decoding and complete public rows. These are intermediate completeness
results. [Register execution construction](../../../../proven/Proven/Trace/Construction/RegisterCompleteness.lean) constructs complete native Proth120 traces for ADD/SUB/TRIADD/ADDI/LUI/AUIPC, register and immediate XOR/OR/AND, all four XOR-rotate forms, SLL/SRL/SRA and their immediate forms, REV8, SLT/SLTU/SLTI/SLTIU, JAL/JALR, all six branches, and the four modular forms from architectural executions and clock capacity, including aliased register histories and derived state/memory permutations. Its [two-step witness](../../../../proven/Proven/Trace/Construction/RegisterCompletenessWitness.lean) crosses a PC limb boundary and aliases all three register ports. The [binary constructors](../../../../proven/Proven/UnifiedReduced/Standard/Construction/Binary/Completeness.lean) supply all source assertions/lookups and native scalar gates in both hosts. A [mixed ADD/XOR/OR witness](../../../../proven/Proven/Trace/Construction/RegisterBinaryWitness.lean) also constructs the complete native trace with a discarded destination. [Immediate binary construction](../../../../proven/Proven/UnifiedReduced/Standard/Construction/BinaryImmediate/Completeness.lean) includes the sign-extension helper lookup in both hosts and native Proth120 trace construction. Its [mixed ADD/XORI/ORI witness](../../../../proven/Proven/Trace/Construction/RegisterImmediateWitness.lean) uses negative immediates and x0 preprocessing. [XOR-rotate construction](../../../../proven/Proven/UnifiedReduced/Standard/Construction/Rotate/Completeness.lean) covers every native rotation in both hosts and extends the Proth120 execution theorem. Its [three-step witness](../../../../proven/Proven/Trace/Construction/RegisterRotateWitness.lean) covers PC carry, full-width values, all-port aliasing, and x0 preprocessing. [Shift/reverse construction](../../../../proven/Proven/UnifiedReduced/Standard/Construction/Shift/Completeness.lean) supplies the seven shift/reverse forms in both hosts and native Proth120 execution. Its [four-step witness](../../../../proven/Proven/Trace/Construction/RegisterShiftWitness.lean) includes negative inputs, amounts 31/0, byte reversal, PC carry and a discarded destination. [Comparison construction](../../../../proven/Proven/UnifiedReduced/Standard/Construction/Comparison/Completeness.lean) supplies SLT/SLTU/SLTI/SLTIU in both hosts and native Proth120 execution. Its [four-step witness](../../../../proven/Proven/Trace/Construction/RegisterComparisonWitness.lean) includes signed and unsigned operands, negative immediates, PC carry, aliasing and x0 preprocessing. [Control-flow construction](../../../../proven/Proven/UnifiedReduced/Standard/Construction/Control/RowCertificate.lean) adds JAL/JALR and all six branches, deriving target alignment from the successful architectural step. Its [five-step witness](../../../../proven/Proven/Trace/Construction/RegisterControlWitness.lean) includes an odd raw JALR target, discarded link writes, an untaken two-byte offset, PC carry and a backward branch. [Word-memory row construction](../../../../proven/Proven/UnifiedReduced/Standard/Construction/Memory/Completeness.lean) constructs LW/SW source assertions, lookups and native scalar gates in both hosts, with all native Proth120 row queries. Its [row witnesses](../../../../proven/Proven/UnifiedReduced/Standard/Construction/Memory/Witness.lean) include a ROM load with distinct shadow-RAM data and a store at the Proth120 RAM boundary, crossing PC and clock limb boundaries. [Mixed register/RAM execution construction](../../../../proven/Proven/Trace/Construction/CellCompleteness.lean) extends the complete native Proth120 trace constructor to LW/SW and all thirty-nine existing forms. It derives actual cell histories and both permutations from architectural execution, tracked address coverage, alignment and clock capacity. The [four-step memory witness](../../../../proven/Proven/Trace/Construction/CellMemoryWitness.lean) loads ROM despite distinct shadow RAM, stores and reloads RAM, and discards an unaligned load. CSR read/write construction and BabyBear execution with bigint, G and round workers are covered by the public [BabyBear](../../Trace/UnifiedReduced/BabyBearCompleteness.lean) and [Proth120](../../Trace/UnifiedReduced/Proth120Completeness.lean) execution-completeness claims for their stated architectural domains. The Proth120 claim constructs exactly 2^21 physical rows, valid native padding, and the actual two inline windows from a successful execution with zero tracked RAM and public starting registers. The [inline soundness claim](../../Trace/UnifiedReduced/Proth120Inline.lean) derives execution and zero boot RAM from that native boundary. BabyBear's claim constructs its active CPU and bigint/G/round submissions. A [trace counterexample](../../../../proven/Proven/UnifiedReduced/Standard/CompletenessCounterexample.lean)
proves why successful RV execution alone is too broad: an unsupported MUL program has no accepted
Proth120 trace realizing its legal one-step run, even with arbitrary inactive padding.

## Proth120 L1 wrap

The wrap imports its own cached unified layout over the prime field of order 7 × 2¹²⁰ + 1.
The importer decodes Montgomery coefficients at radix 2¹²⁸ and retains all 120 structured
equations. The native row theorem connects the physical gates and placements to those
equations, the 15 limb ranges, five pooled lookups, eight clock ranges and the enabled
decoder query. Its lookup premise is exact membership of the physical operands in their
public tables. [Logical artifact](Proth120Artifact.lean) · [Native row](../../Compiler/Proth120Native.lean)

The decoder uses the public program bytes. Word loads and stores use the wrap's
512 KiB ROM boundary. The four modular instructions operate on 32-bit guest words
and return the BabyBear result, including the old destination for fused multiply-add.
The two inline initialization and teardown sets each span 2²¹ rows.
[Execution](Proth120Execution.lean) · [Modular arithmetic](Proth120Modular.lean) · [Memory windows](Proth120Windows.lean)

The cached RAM outputs select the three port tuples and the PC tuple on each side
of the wrap’s single permutation. [Physical RAM wiring and encoding](../../../../proven/Proven/Compiler/Proth120Memory.lean)

The trace proof
recovers execution order and operand histories, then checks the terminal PC and tracked
cell values. CSR reads consume the independently supplied input in clock order. Padding
rows contribute identity factors. The padded theorem requires exact lookup membership
and the masked token permutation and proves one step per participating row.
[CSR rows](Proth120Input.lean) · [Native trace](../../Trace/UnifiedReduced/Proth120NativeTrace.lean) · [Padded trace](../../Trace/UnifiedReduced/Proth120Padding.lean)
