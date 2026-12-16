#!/usr/bin/env bash
# Regenerate the Blake2s cluster lemmas (proof/Proof/RV/Blake/{Cuts,G*,Steps}.lean) from the symbolic run of
# blake2s_compress (proof/gen/Dag.lean) and the compression in proof/gen/blake.py. Run after its code changes.
set -e
cd "$(dirname "$0")/../.."
lake build Proof.RV.Blake.Block >/dev/null
out=$(mktemp -d)
lake env lean --run proof/gen/Dag.lean Blake > "$out/dag.txt"
python3 proof/gen/blake.py "$out" < "$out/dag.txt"
for f in "$out"/*.lean; do
  t=proof/Proof/RV/Blake/$(basename "$f")
  cmp -s "$f" "$t" || cp "$f" "$t"
done
rm -r "$out"
