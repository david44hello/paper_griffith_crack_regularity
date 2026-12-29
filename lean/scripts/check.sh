#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Building Griffith325 and RegistrySolution ==="
lake build Griffith325 RegistrySolution

echo "=== 2. Checking PrintAxioms.lean ==="
lake env lean PrintAxioms.lean

echo "=== 3. Checking comparator ==="
lake --no-cache comparator

echo "=== 4. Checking for sorry/admit/axiom in Griffith325 and RegistrySolution ==="
if grep -rnE '\b(sorry|admit|axiom)\b' Griffith325 Griffith325.lean RegistrySolution.lean; then
  echo "ERROR: Found sorry/admit/axiom in proof sources!" >&2
  exit 1
fi

echo "ALL CHECKS PASSED."
