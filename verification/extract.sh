#!/bin/sh
# Extract the verification crate verification/TARGET, which compiles production's files under proof
# and the formal modules that state the claims, to Lean with Charon and Aeneas. Writes
# verification/TARGET/lean/LIB/Gen/{Types,Funs}.lean, where LIB is the target's Lean library.
#
# Usage: extract.sh TARGET [OUTPUT_DIR]. An explicit output path must be absolute.
#
# CHARON and AENEAS name the binaries. By default they come from the tool cache that
# `cargo hax tools install charon@nightly-2026.10.31 aeneas@build-2b9e3ea` fills; any Charon and
# Aeneas of those versions work.
set -eu
target=${1:?usage: extract.sh TARGET}
cd "$(dirname "$0")/$target"
lib=$(sed -n '/^\[\[lean_lib\]\]/,$ s/^name = "\(.*\)"/\1/p' lean/lakefile.toml)
tools_dir=${XDG_CACHE_HOME:-"$HOME/.cache"}/hax/tools
charon=${CHARON:-"$tools_dir/charon/nightly-2026.10.31/charon"}
aeneas=${AENEAS:-"$tools_dir/aeneas/build-2b9e3ea/aeneas"}

mkdir -p target/llbc
llbc_dir=$(cd target/llbc && pwd)
stage=$(mktemp -d "$llbc_dir/extract.XXXXXX")
trap 'rm -rf "$stage"' EXIT
llbc="$stage/$target.llbc"
"$charon" cargo --preset=aeneas --include "core::option" --dest-file "$llbc" -- --locked --lib

"$aeneas" -backend lean -split-files -loops-to-rec -extra-includes CommonwareVerification.Prelude \
  -dest "$stage" -subdir "$lib/Gen" "$llbc"
out=${2:-"lean/$lib/Gen"}
mkdir -p "$out"
for name in Types Funs; do
  cp "$stage/$lib/Gen/$name.lean" "$out/$name.lean"
done
