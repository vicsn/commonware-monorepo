#!/bin/sh
# Check the QMDB verification: production's QMDB under fuzzing, a reproducible extraction, and the
# Lean proofs of the floor walk, the index chain and exclusion proofs.
#
# Usage: check.sh [LAKE_TARGET...]
#   FUZZ_SECONDS  how long each fuzz target runs (default 60).
#   FAST=1        skip the fuzz targets and `cargo build` for a quick loop on the proofs.
#   LAKE_TARGET   build only these Lean targets, for example CommonwareQmdb.Walk.
# Run it without FAST and without targets before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' ../../.github/toolchains.toml)
  for target in qmdb_any_unordered_operations qmdb_any_ordered_operations qmdb_formal; do
    (cd ../../storage/fuzz && cargo "+$nightly" fuzz run "$target" --fuzz-dir . -- \
      -max_total_time="${FUZZ_SECONDS:-60}" -rss_limit_mb=4000)
  done
  cargo build --locked
fi

../prove.sh qmdb "$@"
