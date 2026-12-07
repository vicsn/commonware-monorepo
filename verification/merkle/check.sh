#!/bin/sh
# Check the Merkle verification: the claims under fuzzing, a reproducible extraction, and the
# Lean proofs. The fuzz targets run in the background while the extraction and the Lean build run.
#
# Usage: check.sh [LAKE_TARGET...]
#   FUZZ_SECONDS  how long each fuzz target runs (default 60).
#   FAST=1        skip the fuzz targets and `cargo build` for a quick loop on the proofs.
#   LAKE_TARGET   build only these Lean targets, for example CommonwareMerkle.Range.
# Run it without FAST and without targets before each commit.
set -eu
cd "$(dirname "$0")"

targets="proofs_malleability qmdb_keyless_operations merkle_batch_operations"
logs=$(mktemp -d)
pids=
cleanup() {
  for pid in $pids; do kill "$pid" 2>/dev/null || true; done
  rm -rf "$logs"
}
trap cleanup EXIT

if [ -z "${FAST:-}" ]; then
  # cargo-fuzz sets RUSTFLAGS itself, which takes precedence over .cargo/config.toml.
  export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }--cfg commonware_stability_WIP"
  nightly=$(sed -n 's/^nightly = "\(.*\)"/\1/p' ../../.github/toolchains.toml)
  for target in $targets; do
    (cd ../../storage/fuzz && exec cargo "+$nightly" fuzz run "$target" --fuzz-dir . -- \
      -max_total_time="${FUZZ_SECONDS:-60}" -rss_limit_mb=4000) >"$logs/$target" 2>&1 &
    pids="$pids $!"
  done
  cargo build --locked
fi

../prove.sh merkle "$@"

if [ -n "$pids" ]; then
  waiting=$pids
  pids=
  set -- $targets
  for pid in $waiting; do
    target=$1
    shift
    if wait "$pid"; then
      echo "$target:"
      tail -n 4 "$logs/$target"
    else
      cat "$logs/$target" >&2
      echo "The fuzz target $target failed." >&2
      exit 1
    fi
  done
fi
