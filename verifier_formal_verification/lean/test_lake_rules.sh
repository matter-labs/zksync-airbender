#!/usr/bin/env bash
# Checks that the rules of lean/safety/LakeRules/ reject cheating: an unproven claim, a weakened proof, an added axiom,
# a spec file importing proof code, unsafe code outside the tactic modules, a file that could be a `module` and is not.
# Each test breaks one file on purpose, runs `lake build Safety`, requires the build to fail with the named rule file's
# message, and restores the file. Run it by hand, now and then, after an edit under lean/safety/; verify.sh and
# independent-verify.sh do not run it. Slow: about 80 s (Apple M3 Max, built tree), since each break and each restore
# rebuilds the touched files, what imports them, and the rules.
# It may start on a tree with uncommitted changes: it restores the exact bytes it found, also when a test fails or it is
# interrupted. A `lake build` afterwards rebuilds the restored files and what imports them (Lake keeps the last build
# only), unless Lake's artifact cache is on (LAKE_ARTIFACT_CACHE=true): the restored files are byte-identical, so it
# restores their earlier build.
#   lean/test_lake_rules.sh
set -euo pipefail
cd "$(dirname "$0")"

# the files it breaks: leaves, so each rebuild is short
SPEC=spec/Fields/Checks.lean            # a spec leaf: only Fields, Proof.Fields.Checks and Proof import it
PROOF=proof/Proof/Fields/Checks.lean    # a proof leaf (not a tactic module): only Proof imports it
COMMON=safety/LakeRules/Common.lean     # a `module` whose imports are all modules
FILES=("$SPEC" "$PROOF" "$COMMON")
SAVED=$(mktemp -d)
for f in "${FILES[@]}"; do mkdir -p "$SAVED/$(dirname "$f")"; cp "$f" "$SAVED/$f"; done
restore() { for f in "${FILES[@]}"; do cmp -s "$SAVED/$f" "$f" || cp "$SAVED/$f" "$f"; done; }
trap 'restore; rm -rf "$SAVED"' EXIT
trap 'exit 130' INT TERM
LOG=.lake/test-lake-rules.log
mkdir -p .lake

# the untouched tree must pass, or a rejection says nothing
lake build Safety > "$LOG" 2>&1 || { tail -20 "$LOG"; echo "FAIL: lake build Safety fails before any break"; exit 1; }

# break <file> <perl expression>: edit the file in place; fails if the edit changed nothing
break_file() {
  perl -0pi -e "$2" "$1"
  ! cmp -s "$SAVED/$1" "$1" || { echo "FAIL: the break of $1 did not apply"; exit 1; }
}

# expect_rejected <what> <Rule: message>...: `lake build Safety` fails, and for each expected message the build log
# holds an error of safety/LakeRules/<Rule>.lean and the message; then restores the files
expect_rejected() {
  local what=$1 rc=0 rules="" m
  shift
  lake build Safety > "$LOG" 2>&1 || rc=$?
  restore
  for m in "$@"; do rules+="${rules:+, }${m%%:*}"; done
  [[ $rc -ne 0 ]] || { echo "FAIL: $rules: $what is NOT rejected (lake build Safety passed; lean/$LOG)"; exit 1; }
  for m in "$@"; do
    grep -q "^error: safety/LakeRules/${m%%:*}\.lean:" "$LOG" && grep -qF -- "$m" "$LOG" \
      || { tail -20 "$LOG"; echo "FAIL: $what: the build failed, but not with '$m' (lean/$LOG)"; exit 1; }
  done
  echo "OK: $rules: $what is rejected"
}

break_file "$SPEC" 's/\z/\ndef LakeRulesTestClaim : Prop := True\n/'
expect_rejected "an unproven claim" \
  "ClaimsToProofs: no theorem of proof/ states the claim Claim.LakeRulesTestClaim"

break_file "$PROOF" 's/^theorem proth120 : Proth120 := .*$/theorem proth120 : Or Proth120 True := .inr trivial/m'
expect_rejected "a weakened proof (Proth120 or True)" \
  "ClaimsToProofs: no theorem of proof/ states the claim Claim.Fields.Checks.Proth120"

break_file "$SPEC" 's/\z/\ndef LakeRulesTestClaim : Prop := False\n/'
break_file "$PROOF" 's/\z/\naxiom lakeRulesTestAxiom : LakeRulesTestClaim\n/'
break_file "$PROOF" 's/\z/theorem lakeRulesTestProof : LakeRulesTestClaim := lakeRulesTestAxiom\n/'
expect_rejected "a claim proven by an added axiom" \
  "ClaimsToProofs: lakeRulesTestProof, the proof of Claim.LakeRulesTestClaim, depends on axiom lakeRulesTestAxiom"

# NoAxiomsOrUnsafeCode imports the other rules, so Lake builds it only once they pass: an axiom that no claim uses
break_file "$PROOF" 's/\z/\naxiom lakeRulesTestAxiom : False\n/'
expect_rejected "an added axiom that no claim uses" \
  "NoAxiomsOrUnsafeCode: lakeRulesTestAxiom: axiom declared in Proof.Fields.Checks"

break_file "$SPEC" 's/^public import Fields.Proth120\n/public import Fields.Proth120\nimport Proof.RV.Attr\n/m'
expect_rejected "a spec file importing proof code" \
  "OnlyTrustedImports: Fields.Checks imports Proof.RV.Attr, not a spec module or a trusted library"

break_file "$PROOF" 's/\z/\nunsafe def lakeRulesTestUnsafe : Nat := 0\n/'
expect_rejected "unsafe code outside the tactic modules" \
  "NoAxiomsOrUnsafeCode: lakeRulesTestUnsafe (Proof.Fields.Checks): unsafe"

break_file "$COMMON" 's/\Amodule\npublic import Lean\npublic import SpecClaims\n/import Lean\nimport SpecClaims\n/'
break_file "$COMMON" 's/^public section\n//m'
expect_rejected "a file that could be a module and is not" \
  "OnlyLeanModules: LakeRules.Common is not a \`module\`, but all its imports are"
