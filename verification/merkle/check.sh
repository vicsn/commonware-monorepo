#!/bin/sh
# Check the Merkle verification: the claims under fuzzing, a reproducible extraction, and the
# Lean proofs. FUZZ_SECONDS sets how long the fuzz target runs (default 60).
set -eu
cd "$(dirname "$0")"
nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' ../../.github/toolchains.toml)
for target in proofs_malleability qmdb_keyless_operations; do
  (cd ../../storage/fuzz && cargo "+$nightly" fuzz run "$target" --fuzz-dir . -- \
    -max_total_time="${FUZZ_SECONDS:-60}" -rss_limit_mb=4000)
done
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
