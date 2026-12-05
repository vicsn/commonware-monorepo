#!/bin/sh
# Extract verification/sake (production's cryptography/src/handshake/sake/rules.rs and the claims
# in cryptography/src/handshake/sake/formal.rs) to Lean with Charon and Aeneas. Writes
# CommonwareSake/Gen/{Types,Funs}.lean.
#
# CHARON and AENEAS name the binaries. By default they come from the tool cache that
# `cargo hax tools install charon@nightly-2026.10.31 aeneas@build-2b9e3ea` fills; any Charon and
# Aeneas of those versions work.
set -eu
cd "$(dirname "$0")"
tools_dir=${XDG_CACHE_HOME:-"$HOME/.cache"}/hax/tools
charon=${CHARON:-"$tools_dir/charon/nightly-2026.10.31/charon"}
aeneas=${AENEAS:-"$tools_dir/aeneas/build-2b9e3ea/aeneas"}

mkdir -p ../target/llbc
llbc_dir=$(cd ../target/llbc && pwd)
stage=$(mktemp -d "$llbc_dir/extract.XXXXXX")
trap 'rm -rf "$stage"' EXIT
llbc="$stage/sake.llbc"
(cd .. && "$charon" cargo --preset=aeneas --dest-file "$llbc" -- --locked --lib)

"$aeneas" -backend lean -split-files -loops-to-rec -extra-includes CommonwareMerkle.Prelude -dest "$stage" -subdir CommonwareSake/Gen "$llbc"
mkdir -p CommonwareSake/Gen
for name in Types Funs; do
  cp "$stage/CommonwareSake/Gen/$name.lean" "CommonwareSake/Gen/$name.lean"
done
rm -f CommonwareSake/Gen/Specs.lean
