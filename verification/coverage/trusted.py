#!/usr/bin/env python3
"""Report how much of the code each formal claim runs is trusted and how much is production.

Inputs:
  --claims    TARGET=TSV pairs: the #claim_coverage output of verification/TARGET, which lists
              every extracted function each claim reaches, the claim itself included

A claim runs the source lines of every function it reaches. A line is trusted if it lies in a
formal module (formal.rs or formal/), which an auditor reads rather than Lean proves about, and
production otherwise. Trusted lines are split by the role of their file (verification/README.md):
  statement   claims.rs and claims/ (inputs, terms): what the claim says
  attacker    attacker.rs: what the adversary controls
  model       environment/model and the shared hash model: what production does not compute
  harness     environment/harness: plumbing that runs production
  extract     environment/extract: searches whose result the claim checks
  other       any other file of a formal module
The doc line groups them as statement, assumptions (attacker and model) and plumbing (harness,
extract and other), each a share of all the lines the claim runs. Lines outside the repository (Rust's core library, which Aeneas extracts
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
ROLES = ("statement", "attacker", "model", "harness", "extract", "other")
GROUPS = {
    "statement": ("statement",),
    "assumptions": ("attacker", "model"),
    "plumbing": ("harness", "extract", "other"),
}


def is_formal(path):
    return path.endswith("/formal.rs") or "/formal/" in path


def role(path):
    """The role of a file of a formal module, from its path below formal/."""
    rest = path.split("/formal/", 1)[1] if "/formal/" in path else ""
    if rest == "claims.rs" or rest.startswith("claims/"):
        return "statement"
    if rest == "attacker.rs" or rest.startswith("attacker/"):
        return "attacker"
    # The hash model that every target shares is cryptography/src/formal/environment.rs.
    if rest == "environment.rs" or rest.startswith("environment/model"):
        return "model"
    if rest.startswith("environment/harness"):
        return "harness"
    if rest.startswith("environment/extract"):
        return "extract"
    return "other"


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
    """Lines by role, plus "production" and "outside"."""
    lines = collections.Counter({r: 0 for r in (*ROLES, "production", "outside")})
    for path, spans in files.items():
        if path is None:
            lines["outside"] += len(spans)
        elif is_formal(path):
            lines[role(path)] += len(spans)
        else:
            lines["production"] += len(spans)
    return lines


def percents(parts):
    """Whole percentages of `parts` that sum to 100, by largest remainder."""
    total = sum(parts)
    if not total:
        return [0] * len(parts)
    exact = [100 * p / total for p in parts]
    out = [int(e) for e in exact]
    for i in sorted(range(len(parts)), key=lambda i: out[i] - exact[i])[: 100 - sum(out)]:
        out[i] += 1
    return out


def doc_line(indent, lines):
    groups = [sum(lines[r] for r in roles) for roles in GROUPS.values()]
    shares = percents([*groups, lines["production"]])
    total = sum(groups) + lines["production"]
    split = ", ".join(f"{name} {p}%" for name, p in zip(GROUPS, shares))
    return f"{indent}/// Depends {sum(shares[:-1])}% on trusted code ({split}) of {total} lines.\n"


def update(path, claim, lines, write):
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
    line = doc_line(indent, lines)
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
    columns = (*ROLES, "production", "outside")
    print("Source lines each claim runs, by role; % is the trusted share of the repository's lines.")
    print(f"{'claim':<42}" + "".join(f" {c[:10]:>10}" for c in columns) + f" {'%':>6}  file")
    totals = collections.Counter()
    for (path, claim), files in sorted(spans.items()):
        lines = count(files)
        totals.update(lines)
        trusted = sum(lines[r] for r in ROLES)
        total = trusted + lines["production"]
        percent = 100 * trusted / total if total else 0
        print(f"{claim:<42}" + "".join(f" {lines[c]:>10}" for c in columns)
              + f" {percent:>5.1f}%  {path}")
        if args.write or args.check:
            if not update(path, claim, lines, args.write):
                stale.append(f"{path}: {claim}")
    trusted = sum(totals[r] for r in ROLES)
    total = trusted + totals["production"]
    print(f"{'all ' + str(len(spans)) + ' claims':<42}" + "".join(f" {totals[c]:>10}" for c in columns)
          + f" {100 * trusted / total if total else 0:>5.1f}%")
    if stale:
        print(f"{'updated' if args.write else 'stale'} doc comments: {len(stale)}")
        for s in stale:
            print(f"  {s}")
        if args.check:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
