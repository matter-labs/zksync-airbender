#!/usr/bin/env bash
# Checks that the fast build rejects cheating: a claim that config.json does not name, an unproven claim, a weakened
# proof, an added axiom, a spec file importing proof code, a spec file that nothing imports, unsafe code outside the
# tactic modules, a file that could be a `module` and is not. Each test breaks one or more files on purpose, runs `lake
# build Challenge LakeRules`, requires the build to fail with the named file's message, and restores the files. Run it
# by hand, now and then, after an edit under lean/comparator/ or lean/dev/LakeRules/; dev-build.sh and audit-verify.sh
# do not run it. Slow: about 90 s (Apple M3 Max, built tree), since each break and each restore rebuilds the touched
# files, what imports them, and the rules.
# It may start on a tree with uncommitted changes: it restores the exact bytes it found, also when a test fails or it is
# interrupted. A `lake build` afterwards rebuilds the restored files and what imports them (Lake keeps the last build
# only), unless Lake's artifact cache is on (LAKE_ARTIFACT_CACHE=true): the restored files are byte-identical, so it
# restores their earlier build.
#   lean/dev/test_lake_rules.sh
set -euo pipefail
cd "$(dirname "$0")/.."

# the files it breaks: leaves, so each rebuild is short
SPEC=spec/Machine/Vectors.lean          # a spec leaf: only Machine and Proof.Deleg.Vectors import it
PROOF=proof/Proof/Deleg/Vectors.lean    # a proof leaf (not a tactic module): only Proof.Deleg and a test import it
COMMON=dev/LakeRules/Common.lean        # a `module` whose imports are all modules
CONFIG=comparator/config.json           # the theorems the audit checks
FILES=("$SPEC" "$PROOF" "$COMMON" "$CONFIG")
SAVED=$(mktemp -d)
for f in "${FILES[@]}"; do mkdir -p "$SAVED/$(dirname "$f")"; cp "$f" "$SAVED/$f"; done
NEWFILE=spec/Fields/LakeRulesTestFile.lean   # a spec file that the tests add: nothing imports it
restore() { for f in "${FILES[@]}"; do cmp -s "$SAVED/$f" "$f" || cp "$SAVED/$f" "$f"; done; rm -f "$NEWFILE"; }
trap 'restore; rm -rf "$SAVED"' EXIT
trap 'exit 130' INT TERM
LOG=.lake/test-lake-rules.log
BUILD="lake build Challenge LakeRules"
mkdir -p .lake

# the untouched tree must pass, or a rejection says nothing
$BUILD > "$LOG" 2>&1 || { tail -20 "$LOG"; echo "FAIL: $BUILD fails before any break"; exit 1; }

# break <file> <perl expression>: edit the file in place; fails if the edit changed nothing
break_file() {
  local before; before=$(mktemp); cp "$1" "$before"
  perl -0pi -e "$2" "$1"
  ! cmp -s "$before" "$1" || { rm -f "$before"; echo "FAIL: the break of $1 did not apply"; exit 1; }
  rm -f "$before"
}
# name_claim <theorem>: adds a theorem name to config.json
name_claim() { break_file "$CONFIG" "s/\"theorem_names\": \\[\\n/\"theorem_names\": [\\n    \"$1\",\\n/"; }

# expect_rejected <what> <file: message>...: the build fails, and for each expected message the build log holds an
# error of <file> (comparator/Challenge, comparator/Solution or dev/LakeRules/<Rule>, without .lean) and the message;
# then restores the files
expect_rejected() {
  local what=$1 rc=0 files="" m
  shift
  $BUILD > "$LOG" 2>&1 || rc=$?
  restore
  for m in "$@"; do files+="${files:+, }$(basename "${m%%: *}")"; done
  [[ $rc -ne 0 ]] || { echo "FAIL: $files: $what is NOT rejected ($BUILD passed; lean/$LOG)"; exit 1; }
  for m in "$@"; do
    grep -q "^error: ${m%%: *}\.lean:" "$LOG" && grep -qF -- "${m#*: }" "$LOG" \
      || { tail -20 "$LOG"; echo "FAIL: $what: the build failed, but not with '$m' (lean/$LOG)"; exit 1; }
  done
  echo "OK: $files: $what is rejected"
}

break_file "$SPEC" 's/\z/\ndef LakeRulesTestClaim : Prop := True\n/'
expect_rejected "a claim that config.json does not name" \
  "comparator/Challenge: config.json does not name Claim.LakeRulesTestClaim" \
  "dev/LakeRules/ClaimsToProofs: comparator/config.json does not name the claim LakeRulesTestClaim"

break_file "$CONFIG" 's/    "Claim\.RV\.StandardVectors",\n//'
expect_rejected "a claim removed from config.json (no Lean file changed)" \
  "comparator/Challenge: config.json does not name Claim.RV.StandardVectors" \
  "dev/LakeRules/ClaimsToProofs: comparator/config.json does not name the claim RV.StandardVectors"

break_file "$SPEC" 's/\z/\ndef LakeRulesTestClaim : Prop := True\n/'
name_claim Claim.LakeRulesTestClaim
expect_rejected "an unproven claim" \
  "comparator/Solution: no theorem of proof/ states LakeRulesTestClaim"

break_file "$PROOF" 's/^(theorem standard_vectors :) StandardVectors .*$/$1 Or StandardVectors True := .inr trivial/m'
expect_rejected "a weakened proof (StandardVectors or True)" \
  "comparator/Solution: no theorem of proof/ states RV.StandardVectors"

break_file "$SPEC" 's/\z/\ndef LakeRulesTestClaim : Prop := False\n/'
name_claim Claim.LakeRulesTestClaim
break_file "$PROOF" 's/\z/\naxiom lakeRulesTestAxiom : LakeRulesTestClaim\n/'
break_file "$PROOF" 's/\z/theorem lakeRulesTestProof : LakeRulesTestClaim := lakeRulesTestAxiom\n/'
expect_rejected "a claim proven by an added axiom" \
  "dev/LakeRules/ClaimsToProofs: the proof of Claim.LakeRulesTestClaim depends on axiom lakeRulesTestAxiom"

# NoAxiomsOrUnsafeCode imports the other rules, so Lake builds it only once they pass: an axiom that no claim uses
break_file "$PROOF" 's/\z/\naxiom lakeRulesTestAxiom : False\n/'
expect_rejected "an added axiom that no claim uses" \
  "dev/LakeRules/NoAxiomsOrUnsafeCode: lakeRulesTestAxiom: axiom declared in Proof.Deleg.Vectors"

break_file "$SPEC" 's/^public import Machine.SpecBlake\n/public import Machine.SpecBlake\nimport Proof.RV.Attr\n/m'
expect_rejected "a spec file importing proof code" \
  "comparator/Challenge: Machine.Vectors imports Proof.RV.Attr, which is not spec, generated data or a library" \
  "dev/LakeRules/OnlyTrustedImports: Machine.Vectors imports Proof.RV.Attr, not a spec module or a trusted library"

printf 'module\n' > "$NEWFILE"
expect_rejected "a spec file that nothing imports (no other file changed)" \
  "comparator/Challenge: Challenge.lean does not import Fields.LakeRulesTestFile"

break_file "$PROOF" 's/\z/\nunsafe def lakeRulesTestUnsafe : Nat := 0\n/'
expect_rejected "unsafe code outside the tactic modules" \
  "dev/LakeRules/NoAxiomsOrUnsafeCode: lakeRulesTestUnsafe (Proof.Deleg.Vectors): unsafe"

break_file "$COMMON" 's/\Amodule\npublic import Lean\n/import Lean\n/'
break_file "$COMMON" 's/^public section\n//m'
expect_rejected "a file that could be a module and is not" \
  "dev/LakeRules/OnlyLeanModules: LakeRules.Common is not a \`module\`, but all its imports are"
