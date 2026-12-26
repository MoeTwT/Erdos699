#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# The Lean environment audit below also follows transitive proof dependencies.
if grep -nE '\b(sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe)\b' \
    Erdos699.lean Erdos699/*.lean; then
  echo "Forbidden proof shortcut in project sources" >&2
  exit 1
fi
lake build
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$audit"
if ! grep -q '^ERDOS699_I7=proved$' "$audit"; then
  echo 'Missing audit for the seventh column' >&2
  exit 1
fi
if ! grep -q '^ERDOS699_I9=proved$' "$audit" || ! grep -q '^ERDOS699_GE9=proved$' "$audit"; then
  echo 'Missing audit for column 9 or all columns from 9 onwards' >&2
  exit 1
fi
if ! grep -q '^ERDOS699_I14=proved$' "$audit" || ! grep -q '^ERDOS699_GE10=proved$' "$audit"; then
  echo 'Missing audit for column 14 or for all columns from 10 onwards' >&2
  exit 1
fi
if grep -q '^ERDOS699_STATUS=proved$' "$audit"; then
  result='Erdős #699 — original statement proved and audited'
elif grep -q '^ERDOS699_STATUS=open$' "$audit"; then
  result='Erdős #699 — OPEN. Only the partial results have been verified.'
  if [[ "${1:-}" == --require-solution ]]; then
    echo "$result" >&2
    exit 1
  fi
else
  echo 'Missing proof status' >&2
  exit 1
fi
echo "$result"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  echo "## $result" >> "$GITHUB_STEP_SUMMARY"
  echo 'Column 7 proved for all valid n, j. Its type and transitive axioms passed the audit.' >> "$GITHUB_STEP_SUMMARY"
  echo 'Column 9 and all later columns passed the type and axiom checks.' >> "$GITHUB_STEP_SUMMARY"
fi
