#!/bin/sh
# Compiles the two files with Lean 4.37.1 and checks what Lean prints. Nothing is written into this folder.
# Needed: elan, https://github.com/leanprover/elan. It installs this version of Lean if it is missing.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
version=leanprover/lean4:v4.37.1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp "$here/Reduction56.lean" "$here/SignExchange.lean" "$out"
cd "$out"
elan run --install $version lean Reduction56.lean -o Reduction56.olean > first.txt || { cat first.txt; exit 1; }
LEAN_PATH="$out" elan run $version lean SignExchange.lean > second.txt || { cat second.txt; exit 1; }
cat first.txt second.txt
if grep -qE "sorry|error" first.txt second.txt; then echo "NOT OK"; exit 1; fi
for name in balancedLimit noAvoider56 rows_of_cup noAvoider56_of_cup; do
    grep -qxE "'Heptagon\.Packet\.$name' depends on axioms: \[propext, (Classical\.)?choice, Quot\.sound\]" first.txt second.txt || { echo "NOT OK: $name"; exit 1; }
done
[ "$(tail -n 2 first.txt | tr '\n' ' ')" = "15960 7793 " ] || { echo "NOT OK: the numbers of positions"; exit 1; }
echo "Both files compile. The axioms and the two numbers are as expected."
