#!/usr/bin/env bash
# Regenerate proof/Proof/RV/Code/<block>.lean from the image (run after demo/build.sh).
# Files whose content is unchanged are not touched, so only the proofs of changed blocks are rebuilt.
set -e
cd "$(dirname "$0")/../.."
lake build Image ImageMop Machine.RV32 >/dev/null
out=$(mktemp -d)
lake env lean proof/gen/Words.lean | awk -v d="$out" '/^=== .* ===$/ { f = d "/" $2 ".lean"; next } { print > f }'
mkdir -p proof/Proof/RV/Code
for f in "$out"/*.lean; do
  t=proof/Proof/RV/Code/$(basename "$f")
  cmp -s "$f" "$t" || cp "$f" "$t"
done
for t in proof/Proof/RV/Code/*.lean; do [ -e "$out/$(basename "$t")" ] || rm "$t"; done
rm -r "$out"
