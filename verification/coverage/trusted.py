#!/usr/bin/env python3
"""Report how much of the code each formal claim runs is trusted and how much is production.

Inputs:
  --claims    TARGET=TSV pairs: the #claim_coverage output of verification/TARGET, which lists
              every extracted function each claim reaches, the claim itself included

A claim runs the source lines of every function it reaches. A line is trusted if it lies in a
formal module (formal.rs or formal/), which an auditor reads rather than Lean proves about, and
production otherwise. Lines outside the repository (Rust's core library, which Aeneas extracts
from /rustc) count as neither. Lines are counted once per claim, so a loop that Aeneas extracts
as a function of its own does not count twice.

Without a flag the script prints one row per claim. With --write it sets the last line of each
claim's doc comment to the percentage of trusted lines; with --check it fails if any such line
is missing or differs.
"""

import argparse
import collections
import os
import re
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
MARKER = re.compile(r"^(\s*)/// Depends \d+% on trusted code")


def is_formal(path):
    return path.endswith("/formal.rs") or "/formal/" in path


def repo_path(target, file):
    """The path of `file` from the repository root, or None if it lies outside it."""
    if os.path.isabs(file):
        return None
    path = os.path.normpath(os.path.join("verification", target, file))
    return None if path.startswith("..") else path


def lines_by_claim(pairs):
    """For each (claim file, claim), the lines it runs, by file."""
    spans = collections.defaultdict(lambda: collections.defaultdict(set))
    for pair in pairs:
        target, tsv = pair.split("=", 1)
        key = None
        for row in open(tsv):
            fields = row.rstrip("\n").split("\t")
            if len(fields) != 6:
                continue
            claim, _, rust, file, lo, hi = fields
            path = repo_path(target, file)
            # #claim_coverage prints each claim before what it reaches.
            if rust.endswith(f"::claims::{claim}") and path and is_formal(path):
                key = (path, claim)
                if key in spans:
                    sys.exit(f"{claim} of {path} appears twice")
            if key is None or key[1] != claim:
                sys.exit(f"{tsv}: a row of {claim} precedes the claim's own row")
            spans[key][path].update(range(int(lo), int(hi) + 1))
    return spans


def count(files):
    trusted = production = outside = 0
    for path, lines in files.items():
        if path is None:
            outside += len(lines)
        elif is_formal(path):
            trusted += len(lines)
        else:
            production += len(lines)
    return trusted, production, outside


def doc_line(indent, trusted, production):
    total = trusted + production
    percent = round(100 * trusted / total) if total else 0
    return (
        f"{indent}/// Depends {percent}% on trusted code: {trusted} of the {total} source lines it "
        "runs are in formal modules.\n"
    )


def update(path, claim, trusted, production, write):
    """Set the claim's last doc line; returns whether it already held that line."""
    full = os.path.join(ROOT, path)
    text = open(full).readlines()
    sig = re.compile(rf"^\s*(pub(\([^)]*\))?\s+)?fn {re.escape(claim)}\b")
    starts = [i for i, line in enumerate(text) if sig.match(line)]
    if len(starts) != 1:
        sys.exit(f"{path}: expected one definition of {claim}, found {len(starts)}")
    i = starts[0]
    while i > 0 and text[i - 1].lstrip().startswith("#["):
        i -= 1
    if i == 0 or not text[i - 1].lstrip().startswith("///"):
        sys.exit(f"{path}: {claim} has no doc comment")
    indent = re.match(r"^\s*", text[i - 1]).group(0)
    line = doc_line(indent, trusted, production)
    if MARKER.match(text[i - 1]):
        if text[i - 1] == line:
            return True
        text[i - 1] = line
    else:
        text.insert(i, line)
    if write:
        open(full, "w").writelines(text)
    return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--claims", nargs="+", required=True, metavar="TARGET=TSV")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="update the claims' doc comments")
    mode.add_argument("--check", action="store_true", help="fail if a doc comment is stale")
    args = parser.parse_args()

    spans = lines_by_claim(args.claims)
    stale = []
    print(f"{'claim':<44} {'trusted':>7} {'production':>10} {'outside':>7} {'% trusted':>9}  file")
    for (path, claim), files in sorted(spans.items()):
        trusted, production, outside = count(files)
        total = trusted + production
        percent = 100 * trusted / total if total else 0
        print(f"{claim:<44} {trusted:>7} {production:>10} {outside:>7} {percent:>8.1f}%  {path}")
        if args.write or args.check:
            if not update(path, claim, trusted, production, args.write):
                stale.append(f"{path}: {claim}")
    totals = [sum(c) for c in zip(*(count(f) for f in spans.values()))] or [0, 0, 0]
    print(
        f"{len(spans)} claims; summed over claims: {totals[0]} trusted, {totals[1]} production, "
        f"{totals[2]} outside the repository"
    )
    if stale:
        print(f"{'updated' if args.write else 'stale'} doc comments: {len(stale)}")
        for s in stale:
            print(f"  {s}")
        if args.check:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
