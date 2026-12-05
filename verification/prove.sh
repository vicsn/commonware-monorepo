#!/bin/sh
# Extract verification/TARGET again, fail if the committed extraction differs, and build its Lean
# proofs, failing on any error or `sorry`.
#
# Usage: prove.sh TARGET [LAKE_TARGET...]
#   LAKE_TARGET  build only these Lean targets, for example CommonwareMerkle.Range.
set -eu
target=${1:?usage: prove.sh TARGET [LAKE_TARGET...]}
shift
here=$(cd "$(dirname "$0")" && pwd)
"$here/extract.sh" "$target"
cd "$here/$target/lean"
lib=$(sed -n '/^\[\[lean_lib\]\]/,$ s/^name = "\(.*\)"/\1/p' lakefile.toml)
if [ -n "$(git status --porcelain -- "$lib/Gen")" ]; then
  git diff -- "$lib/Gen"
  echo "The committed extraction differs from the Rust; commit the regenerated files." >&2
  exit 1
fi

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
