#!/usr/bin/env bash
# Axiom audit: fails unless every audited theorem depends exactly on
# [propext, Classical.choice, Quot.sound], and no escape hatches occur in the sources.
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -rnE '\bsorry\b|native_decide|^[[:space:]]*axiom[[:space:]]|\badmit\b|implemented_by|\bunsafe\b|@\[extern|ofReduceBool|csimp' Determinantal PermN Perm5 Perm6 Perm7 Chow Hafnian Pfaffian Determinantal.lean PermN.lean Perm5.lean Perm6.lean Perm7.lean Chow.lean Hafnian.lean Pfaffian.lean; then
  echo "FAIL: forbidden construct found in sources" >&2
  exit 1
fi

out="$(lake env lean Audit.lean 2>&1)"
echo "$out"
expected="depends on axioms: [propext, Classical.choice, Quot.sound]"
n_total=$(grep -c "^#print axioms" Audit.lean)
n_ok=$(echo "$out" | grep -cF "$expected" || true)
n_lines=$(echo "$out" | grep -c . || true)
if [ "$n_ok" -ne "$n_total" ] || [ "$n_lines" -ne "$n_total" ]; then
  echo "FAIL: axiom audit ($n_ok of $n_total theorems clean, $n_lines output lines)" >&2
  exit 1
fi
echo "OK: all $n_total audited theorems depend only on propext, Classical.choice, Quot.sound"
