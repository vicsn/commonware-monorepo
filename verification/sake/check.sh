#!/bin/sh
# Check the SAKE verification: the claims' Rust tests, a reproducible extraction, and the Lean
# proofs.
#
# Usage: check.sh [LAKE_TARGET...]
#   FAST=1       skip the Rust tests and `cargo build` for a quick loop on the proofs.
#   LAKE_TARGET  build only these Lean targets, for example CommonwareSake.Secrecy.
# Run it without FAST and without targets before each commit.
set -eu
cd "$(dirname "$0")"

if [ -z "${FAST:-}" ]; then
  (cd ../.. && cargo test --locked -p commonware-cryptography --lib handshake::sake)
  cargo build --locked
fi

lean/extract.sh
if [ -n "$(git status --porcelain -- lean/CommonwareSake/Gen)" ]; then
  git diff -- lean/CommonwareSake/Gen
  echo "The committed extraction differs from the Rust; commit the regenerated files." >&2
  exit 1
fi

cd lean
mkdir -p .lake
rm -f .lake/build.failed
{ lake build "$@" 2>&1 || echo "$?" >.lake/build.failed; } | tee .lake/build.log
if [ -e .lake/build.failed ]; then
  echo "The Lean build failed." >&2
  exit 1
fi
if grep -q 'declaration uses .sorry' .lake/build.log; then
  echo "A proof uses sorry." >&2
  exit 1
fi
