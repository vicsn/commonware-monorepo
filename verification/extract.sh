#!/bin/sh
# Extract production's code under proof and the formal modules that state the claims to Lean with
# Charon and Aeneas. Writes verification/TARGET/lean/LIB/Gen/{Types,Funs}.lean, where LIB is the
# target's Lean library.
#
# A target with a file extract.args extracts modules of a workspace crate directly: the file holds
# Charon's options (which modules to start from), then `--` and Cargo's (which package), and the
# crate is compiled with `--cfg commonware_formal`, which compiles its formal modules. Any other
# target is a verification crate, verification/TARGET, that compiles the files under proof and the
# formal modules through #[path].
#
# Usage: extract.sh TARGET, for example extract.sh merkle.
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
if [ -f extract.args ]; then
  # shellcheck disable=SC2046 # the file holds one option per word
  set -- $(cat extract.args)
  target_dir="$(pwd)/target/charon"
  (cd ../.. && CARGO_TARGET_DIR="$target_dir" RUSTFLAGS="--cfg commonware_formal" \
    "$charon" cargo --preset=aeneas --dest-file "$llbc" "$@")
else
  "$charon" cargo --preset=aeneas --dest-file "$llbc" -- --locked --lib
fi

"$aeneas" -backend lean -split-files -loops-to-rec -extra-includes CommonwareVerification.Prelude \
  -dest "$stage" -subdir "$lib/Gen" "$llbc"
mkdir -p "lean/$lib/Gen"
for name in Types Funs; do
  cp "$stage/$lib/Gen/$name.lean" "lean/$lib/Gen/$name.lean"
done
