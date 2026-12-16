#!/usr/bin/env bash
# Fetch the pinned lean-sail (the Lean library the generated Sail model needs) and apply our patches (none at present).
# lean-sail has no licence upstream, so it is NOT committed here: this script recreates it on demand.
#   tools/sail/fetch-lean-sail.sh [dest]   # default dest: lean/generated/sail-rv32/lean-sail (gitignored); no-op if already current
#   tools/sail/fetch-lean-sail.sh --rev    # print the pinned commit
set -euo pipefail

LEANSAIL_REPO=https://github.com/rems-project/lean-sail.git
LEANSAIL_REV=e4745c82fe329f162700020dcd31da6b342473b9   # tag v10 (2026-11-09), upstream toolchain v4.34.1

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[[ "${1:-}" == "--rev" ]] && { echo "$LEANSAIL_REV"; exit 0; }
DEST="${1:-$HERE/../../lean/generated/sail-rv32/lean-sail}"
shopt -s nullglob
PATCHES=("$HERE"/patches/lean-sail-*.patch)
shopt -u nullglob

# stamp = pinned rev + hash of our patches: refetch only when either changes
stamp="$LEANSAIL_REV $(cat /dev/null ${PATCHES[@]+"${PATCHES[@]}"} | git hash-object --stdin)"
[[ -f "$DEST/.fetched" && "$(cat "$DEST/.fetched")" == "$stamp" ]] && exit 0

echo ">> fetch lean-sail $LEANSAIL_REV -> $DEST" >&2
rm -rf "$DEST"; mkdir -p "$DEST"
git -C "$DEST" init -q
git -C "$DEST" remote add origin "$LEANSAIL_REPO"
git -C "$DEST" fetch -q --depth 1 origin "$LEANSAIL_REV"
git -C "$DEST" checkout -q FETCH_HEAD
[[ "$(git -C "$DEST" rev-parse HEAD)" == "$LEANSAIL_REV" ]] || { echo "lean-sail rev mismatch" >&2; exit 1; }
for p in ${PATCHES[@]+"${PATCHES[@]}"}; do
  echo ">> apply $(basename "$p")" >&2; git -C "$DEST" apply --whitespace=nowarn "$p"
done
rm -rf "$DEST/.git"
echo "$stamp" > "$DEST/.fetched"
