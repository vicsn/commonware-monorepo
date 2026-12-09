#!/bin/sh
# Test the Rust claims, reproduce the extraction, and build the Lean proofs.
set -eu
cd "$(dirname "$0")"
cargo test --locked --features arbitrary

extracted=$(mktemp -d)
trap 'rm -rf "$extracted"' EXIT
generated=lean/CommonwareSimplex/Gen
../extract.sh simplex "$extracted"
diff -ru "$generated" "$extracted"

cd lean
lake build CommonwareSimplex
