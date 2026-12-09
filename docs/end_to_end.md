# Running prover end to end

This document focuses on the Airbender side of the flow: starting from a RISC-V binary, confirming the program output, generating a proof artifact, and validating that artifact locally.

## 1. Prepare the binary and input

Use `riscv_common::guest_exit_success` for program output and `guest_exit_error`
to abort. Recursion guests use `exit_execution_recursion_extended` or
`exit_execution_recursion_zk_extended`. Rebuild programs compiled with an
earlier `riscv_common` so the prover can find the current `EXIT_TAIL_SEQUENCE`.

If you want to prove a custom program, start by checking that it runs and returns the expected output:

```shell
cargo run --release -p cli -- run --bin examples/hashed_fibonacci/app.bin --input-file examples/hashed_fibonacci/input.txt
```

Compare x10–x17, the program output, with the verified proof output later.
The remaining words printed by `run`, x18–x25, hold the recursion chain digest.
Registers x26–x29 hold the recursion chain state. The state contains the counts
of extra unrolled layers, standard unified rounds, and recurrent compression
steps, followed by the milestone mask. `guest_exit_success` zeros x18–x29.

## 2. Generate a proof artifact

### CPU backend

```shell
cargo run --release -p cli -- prove \
  --bin examples/hashed_fibonacci/app.bin \
  --input-file examples/hashed_fibonacci/input.txt \
  --output-dir /tmp \
  --output-file proof.json
```

### GPU backend

```shell
cargo run --release -p cli --features gpu -- prove \
  --bin examples/hashed_fibonacci/app.bin \
  --input-file examples/hashed_fibonacci/input.txt \
  --output-dir /tmp \
  --output-file proof.json \
  --backend gpu
```

Notes:

- `prove` defaults to the `recursion-unified` target, so the artifact already contains the full active recursion pipeline.
- If your `.text` section is not the default sibling file, pass it explicitly with `--text`.
- If you need to tighten resource limits, use `--cycles-bound` and `--ram-size`.

## 3. Verify the artifact

```shell
cargo run --release -p cli -- verify \
  --proof /tmp/proof.json \
  --bin examples/hashed_fibonacci/app.bin
```

The verifier prints the public output on success. It should match the output from step 1.

## 4. Optional staged proving

If you want to keep the base proof and continue later, split the work into two steps:

```shell
cargo run --release -p cli -- prove \
  --bin examples/hashed_fibonacci/app.bin \
  --input-file examples/hashed_fibonacci/input.txt \
  --target base \
  --output-dir /tmp \
  --output-file base.json

cargo run --release -p cli -- continue-proof \
  --proof /tmp/base.json \
  --bin examples/hashed_fibonacci/app.bin \
  --target recursion-unified \
  --output-dir /tmp \
  --output-file proof.json
```

## 5. Continue to the L1 target

The flow can continue from unified recursion with `--target compression`, then
`--target l1`. The generated EVM verifier verifies the L1 wrap proof.
See the [CLI guide](../tools/cli/README.md) for proving commands and the
[fixture guide](../fixtures/README.md) for artifact production and EVM verification.
