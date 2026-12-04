#!/bin/sh
# Report which public entrypoints of commonware-storage reach functions that the formal claims
# cover. An optional argument limits the report to entrypoints under a file prefix, for example
# `verification/coverage/run.sh storage/src/qmdb/`. Outputs go to $OUT (default
# target/claim-coverage).
#
# Needs cargo-dylint and the Dylint toolchain (just install-dylint-toolchain), the pinned nightly
# for rustdoc JSON, and the Lean builds of verification/merkle and verification/qmdb.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
out=${OUT:-$root/target/claim-coverage}
mkdir -p "$out"
nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' "$root/.github/toolchains.toml")
cd "$root"

# The public entrypoints.
cargo "+$nightly" rustdoc -q -p commonware-storage --lib -- -Z unstable-options --output-format json

# The call graph. The lint runs only when Cargo checks the crate again.
if [ ! -f "$out/commonware_storage.json" ]; then
  touch storage/src/lib.rs
fi
CLAIM_CALLGRAPH_OUT="$out" cargo dylint -q --path verification/coverage/callgraph -- \
  -p commonware-storage --lib

# The functions each claim reaches.
(cd verification/merkle/lean && lake build -q CommonwareMerkle.Coverage &&
  lake env lean ../../coverage/merkle.lean > "$out/merkle.tsv")
(cd verification/qmdb/lean && lake env lean ../../coverage/qmdb.lean > "$out/qmdb.tsv")

python3 -I verification/coverage/report.py \
  --rustdoc target/doc/commonware_storage.json \
  --graph "$out/commonware_storage.json" \
  --claims "$out/merkle.tsv" "$out/qmdb.tsv" \
  --only "${1:-}" \
  --json "$out/report${1:+-$(echo "$1" | tr / -)}.json"
