#!/bin/sh
# Check the Reed-Solomon coding verification: the claims' Rust tests, a reproducible extraction,
# and the Lean proofs.
#
# Usage: check.sh [LAKE_TARGET...]
#   FAST=1       skip the Rust tests and `cargo build` for a quick loop on the proofs.
#   LAKE_TARGET  build only these Lean targets, for example CommonwareCoding.Correct.
# Run it without FAST and without targets before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  (cd ../.. && cargo test --locked -p commonware-coding --lib reed_solomon)
  cargo build --locked
fi

../prove.sh coding "$@"
