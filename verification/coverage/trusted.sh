#!/bin/sh
# Report, for every formal claim, how many of the source lines it runs are trusted (in a formal
# module, formal.rs or formal/) and how many are production, with verification/coverage/trusted.py.
# Arguments go to trusted.py: --write sets the last line of each claim's doc comment to its
# percentage of trusted lines, and --check fails if one is stale. Outputs go to $OUT (default
# target/claim-coverage).
#
# Needs the Lean builds of every target (verification/T/check.sh or verification/prove.sh T).
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
out=${OUT:-$root/target/claim-coverage}
mkdir -p "$out"
cd "$root/verification"
claims=""
for target in merkle qmdb sake reed_solomon coding; do
  (cd "$target/lean" && lake build -q CommonwareVerification.Coverage &&
    lake env lean "../../coverage/$target.lean" > "$out/$target.tsv")
  claims="$claims $target=$out/$target.tsv"
done
# shellcheck disable=SC2086
python3 -I coverage/trusted.py --claims $claims "$@"
