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

../prove.sh sake "$@"
