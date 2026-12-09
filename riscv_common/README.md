# RiscV common

Crate that should be used by programs that are proven with risc_v prover.

It contains the functions to access CSR registers, and to return results at the end of computation.

Use `guest_exit_success` to return eight output words or `guest_exit_error` to
abort execution. The error exit is unsatisfiable in circuits. Recursion guests use
`exit_execution_recursion_extended` or `exit_execution_recursion_zk_extended`.

On a successful exit, x10–x17 hold the program output, x18–x25 hold the
recursion chain digest, and x26–x29 hold the recursion chain state. The state
contains the counts of extra unrolled layers, standard unified rounds, and
recurrent compression steps, followed by the milestone mask.
`guest_exit_success` zeros x18–x29.

Rebuild programs compiled with an earlier `riscv_common`. The prover locates
the exit PC by requiring exactly one occurrence of `EXIT_TAIL_SEQUENCE`.

See `examples/basic_fibonacci` on how to use.
