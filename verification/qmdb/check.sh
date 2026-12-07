#!/bin/sh
# Check the QMDB verification: production's QMDB under fuzzing, the claims on small inputs, a
# reproducible extraction, and the Lean proofs of the floor walk, the index chain and exclusion
# proofs.
#
# Usage: check.sh [LAKE_TARGET...]
#   FUZZ_SECONDS  how long each fuzz target runs (default 60).
#   FAST=1        skip the fuzz targets and the claims' tests for a quick loop on the proofs.
#   LAKE_TARGET   build only these Lean targets, for example CommonwareQmdb.Walk.
# Run it without FAST and without targets before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' ../../.github/toolchains.toml)
  for target in qmdb_any_unordered_operations qmdb_any_ordered_operations; do
    (cd ../../storage/fuzz && cargo "+$nightly" fuzz run "$target" --fuzz-dir . -- \
      -max_total_time="${FUZZ_SECONDS:-60}" -rss_limit_mb=4000)
  done
  (cd ../.. && cargo test --locked -p commonware-storage --lib -- \
    qmdb::floor::tests::floor_walk_claim index::formal qmdb::current::ordered::formal)
fi

../prove.sh qmdb "$@"
