#!/usr/bin/env bash
# The audit: every claim of the spec is proven, for the binaries and the Sail model pinned here.
# Linux only (the proofs are built in a sandbox, bubblewrap). About 25 min, up to 15 GB of memory; the first run also
# builds the Sail compiler (12 min). Needs Lean (elan), opam, z3, git, cmake (with a C compiler) and jq.
#
# READ, in this order:
#   this file                         three steps
#   lean/comparator/DumpImage.lean    writes the bytes of a Lean image back out (step 2)
#   lean/comparator/config.json       the theorems checked, the axioms allowed, the kernels
#   lean/comparator/Challenge.lean    the rule that states every claim of the spec as a theorem
#   lean/spec/                        what the claims mean
#   lean/lakefile.toml, lean/lean-toolchain    the build's settings and the versions of Lean and Mathlib
# Not read: lean/proof/, lean/dev/, lean/test/ (test vectors) and dev-build.sh (the fast everyday check, which predicts
# this audit).
#
# TRUST:
#   Lean               its kernel and the four other kernels it ships; the axioms propext, Classical.choice, Quot.sound
#   Mathlib            states the field arithmetic of the spec
#   Sail RISC-V model  the official sail-riscv release 0.17.1, compiled to Lean by the Sail compiler in step 1:
#                      no patch, no edit, nothing of ours in it but the config changes listed in step 1
#   lean-sail          the library the model imports
#   the two binaries   demo/build/app.bin and app_mop.bin as committed. Step 2 checks that the Lean images equal
#                      them. Not rebuilt from the Rust source here (dev-build.sh does that)
#   lean/spec/         transcribed by hand: Blake2s (RFC 7693), Keccak-f[1600] (FIPS 202), Airbender's decoder,
#                      precompiles and verifier algorithms, each from the source cited at its definition
set -euo pipefail
cd "$(dirname "$0")/lean"

# 1. generate the Sail model: the official sail-riscv release 0.17.1, compiled to Lean with Airbender's config

# Sail compiler: head of its main branch (2026-12-22), since its latest release (0.20.3) cannot write Lean for this
# model
opam pin add -y git+https://github.com/rems-project/sail.git#e2275f8877e82c6d9ca1039d8ee1559603ea80a7

[ -d generated/sail-riscv ] \
  || git clone -q --depth 1 --branch 0.17.1 https://github.com/riscv/sail-riscv generated/sail-riscv
git -C generated/sail-riscv diff --quiet 0.17.1      # the files on disk are exactly release 0.17.1

# Airbender's config: upstream's stock RV32 config, with the changes below. Upstream's build setup writes the stock
# config (https://github.com/riscv/sail-riscv/tree/0.17.1/config); rv32d_v256_e32.json is the one that its own Lean
# model uses. `opam exec` because that setup looks for the Sail compiler
opam exec -- cmake -S generated/sail-riscv -B generated/sail-build -DCMAKE_BUILD_TYPE=Release > /dev/null
sed 's|//.*||' generated/sail-build/config/rv32d_v256_e32.json > generated/stock.json    # drop its comments
jq '
  # every extension off ...
  .extensions[].supported = false
  | .extensions.V.support_level = "Disabled"
  | .extensions.Stateen.Smstateen.supported = false
  | .extensions.Stateen.Ssstateen.supported = false
  # ... except the four that the instructions of Airbender need
  | .extensions.M.supported = true          # mul, div, rem
  | .extensions.Zicsr.supported = true      # control registers
  | .extensions.Zimop.supported = true      # the MOP instructions
  | .extensions.Zbkb.supported = true       # rev8
  # no timer or test interrupt device: their addresses lie inside the RAM of Airbender
  | .platform.clint.supported = false
  | .platform.simple_interrupt_generator.supported = false
  # four settings whose stock values Sail rejects once those extensions are off
  | .memory.physaddr_bits = 32                        # 34 needs Sv32
  | .base.hpmevent_width_bits = 32                    # 56 needs Sscofpmf
  | .base.mstatus.fs_legal_states = "ExtContext_Off"  # needs S or F
  | .base.mstatus.vs_legal_states = "ExtContext_Off"  # needs S or vectors
' generated/stock.json > generated/airbender.json

# upstream's command for its own Lean model (https://github.com/riscv/sail-riscv/blob/0.17.1/model/CMakeLists.txt),
# with three differences: the config above; our output folder; and upstream's RiscvExtrasExecutable.lean, which
# defines the platform functions that its default RiscvExtras.lean declares as axioms
(cd generated/sail-riscv/model && opam exec -- sail riscv.sail_project --all-modules \
  --config ../../airbender.json \
  --lean --lean-output-dir ../.. --lean-force-output -o SailRV32 \
  --lean-import-file ../handwritten_support/RiscvExtrasExecutable.lean \
  --strict-var --strict-bitvector --strict-exponentials --require-version 0.20.3 \
  --lean-non-beq-type instruction --lean-non-beq-type instr_info --lean-non-beq-type HartState \
  --lean-non-beq-type ExecutionResult --lean-non-beq-type Step \
  --lean-noncomputable \
  --lean-noncomputable-function encdec_forwards --lean-noncomputable-function encdec_backwards \
  --lean-noncomputable-function encdec_forwards_matches --lean-noncomputable-function encdec_backwards_matches \
  --lean-noncomputable-function encdec_compressed_forwards --lean-noncomputable-function encdec_compressed_backwards \
  --lean-noncomputable-function encdec_compressed_forwards_matches \
  --lean-noncomputable-function encdec_compressed_backwards_matches)

# download Mathlib and lean-sail at the tags that lakefile.toml and the model name (writes lake-manifest.json)
lake update

# 2. the Lean images are the committed binaries, byte for byte
lake exe dump_image app | cmp - ../demo/build/app.bin
lake exe dump_image app_mop | cmp - ../demo/build/app_mop.bin

# 3. every theorem that config.json names is proven as Challenge.lean states it (`lake env` puts the kernels that
#    ship with Lean on the path)
lake env lake comparator --config comparator/config.json
