#!/bin/sh
# Check the Merkle verification: Rust tests, a reproducible extraction, and the Lean proofs.
set -eu
cd "$(dirname "$0")"
(cd ../.. && just test -p commonware-storage element_spec)
cargo build --locked
lean/extract.sh
if [ -n "$(git status --porcelain -- lean/CommonwareMerkle/Gen)" ]; then
  git diff -- lean/CommonwareMerkle/Gen
  echo "The committed extraction differs from the Rust; commit the regenerated files." >&2
  exit 1
fi
cd lean
lake build 2>&1 | tee .lake/build.log
if grep -q 'declaration uses .sorry' .lake/build.log; then
  echo "A proof uses sorry." >&2
  exit 1
fi
