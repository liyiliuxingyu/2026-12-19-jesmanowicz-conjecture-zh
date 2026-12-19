#!/usr/bin/env bash
# Run inside the Lean project, after lake has fetched the pinned mathlib.
# If using a prebuilt mathlib: export LEAN_PATH first and supply --prebuilt.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != --prebuilt ]]; then
    exec lake env bash recheck.sh --prebuilt
fi
if [[ -z "${LEAN_PATH:-}" ]]; then
    echo "Expected LEAN_PATH for the prebuilt mathlib tree." >&2
    exit 1
fi
orig="$PWD"
folder=$(mktemp -d)
trap 'rm -f -- "$folder"/JesAudit/*.lean "$folder"/JesAudit/*.olean "$folder"/JesAudit.lean "$folder"/JesAudit.olean; rmdir -- "$folder"/JesAudit "$folder"' EXIT
mkdir "$folder/JesAudit"
cp "$orig"/JesAudit/*.lean "$folder/JesAudit/"
cp "$orig"/JesAudit.lean "$folder/"
export LEAN_PATH="$folder:$LEAN_PATH"
cd "$folder"
lean --version
for part in Gain Slots Integrals Local Arch Primes Reduced Sum Height Normalize Lifting Equal Triple Sieve Comparison ReverseSmall ReverseLarge Order Narrow Gap Unit Data Coverage Series; do
    echo "Checking JesAudit.$part"
    lean -j 6 -o "JesAudit/$part.olean" "JesAudit/$part.lean"
done
lean -j 6 -o JesAudit.olean JesAudit.lean
echo "PASS: conditional jesmanowicz checked with three named inputs."
