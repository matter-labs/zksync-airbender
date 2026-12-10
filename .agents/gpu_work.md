# GPU Work

Applies only to GPU-related code or commands that use the local GPU.

- Run from the repository root.
- If you touch a GPU crate, read that crate's `AGENTS.md`.
- GPU-crate Rust tests have **two safe harnesses** (the crates carry no `#[serial]` annotations):
  - **cargo-nextest** — use for unattended, full-suite, or milestone runs: `.config/nextest.toml`'s `gpu-serial` group serializes GPU tests, terminates hung tests after 20 min (a hung kernel no longer wedges the suite; the cap is sized so heavy `--run-ignored` proof/e2e tests survive it), runs the rest of the suite after a failure (fail-fast is off in the config; pass `--fail-fast` when iterating), and gives each test a fresh CUDA context (sticky errors don't cascade). Costs ~220 ms CUDA init per test.
  - **plain `cargo test`** — use for attended, iterative, filtered runs: the pre-main guard (`gpu_core::force_serial_libtest!()`) forces `RUST_TEST_THREADS=1` fail-closed (inherited env values are overridden; a parallel `--test-threads` flag aborts the binary; `AB_GPU_TESTS_ALLOW_PARALLEL=1` bypasses deliberately). Zero per-test overhead; downside is no hung-test termination and a shared CUDA context. Lib unit tests only — a `tests/` integration target must invoke the macro at its own root.
  - Tests in `cpu_*` modules (or `cpu_*`-named tests) are declared GPU-free and run parallel under nextest (config override).
- For Rust tests, always split compile and run with `cargo nextest run --no-run` first unless the user explicitly asks for a different flow or the command truly cannot be split.
- For compute-heavy GPU tests or prover runs, prefer `--release` by default. Use debug builds only for quick smoke checks, compile-only validation, or when the task explicitly needs debug assertions/symbols.
- For local profiling output, default to ignored or temporary locations so the worktree stays clean.
- Prefer an ignored repo-local directory under `target/` for profiler reports and other generated diagnostics, or `/tmp/...` when the output is only needed for ad hoc inspection.

Default workflow for Rust GPU tests: build, then run (the cargo re-check nextest does before running is a fast no-op):

```bash
# 1. Build
cargo nextest run -p <crate> --release --no-run

# 2. Run
cargo nextest run -p <crate> --release <filter>
```

Filtering:

- Substring, like libtest: positional args (`... --release proof_matrix`).
- Exact test: `-E 'test(=module::submodule::some_gpu_test)'`.
- Ignored/e2e tests: append `--run-ignored only` (or `all` to include normal tests too).
- Live stdout for one test: `--no-capture`.

The libtest fast path uses the same split:

```bash
cargo test -p <crate> --release --no-run
cargo test -p <crate> --release <filter>
```

Profiling uses `.agents/bin/cargo_test_executables.py` to hand the built test binary to `ncu`/`nsys` (see `gpu/circuit_prover/docs/profiling.md`).
