#!/usr/bin/env python3
"""Report which public entrypoints of a crate reach functions that formal claims cover.

Inputs:
  --rustdoc   rustdoc JSON of the crate (the public entrypoints)
  --graph     the crate's call graph, written by the claim_callgraph Dylint library
  --claims    TSV files from #claim_coverage (the extracted functions each claim reaches)

A function is proved if a claim reaches it and it lies outside the formal modules (formal.rs
and formal/), so that only production code counts. For each entrypoint the report gives the proved
functions it reaches, the glue (unproved functions it reaches that lie on a path to a proved
function) and how many other unproved functions of the crate it reaches. The search does not
continue past a proved function: what a proved function calls is part of its proof, and the
trait implementations it dispatches to are the claims' assumptions, listed separately.

The call graph over-approximates trait dispatch (a generic call reaches every implementation in
the crate), so reachability is an upper bound.
"""

import argparse
import collections
import json
import re
import sys

# Traits whose implementations are not entrypoints worth reporting.
SKIPPED_TRAITS = {
    "Clone", "Debug", "Display", "PartialEq", "Eq", "PartialOrd", "Ord", "Hash", "Default",
    "Drop",
}


def norm(path):
    """The path from the crate's `src` directory's parent, e.g. `storage/src/x.rs`."""
    path = path.replace("\\", "/")
    match = re.search(r"(?:^|/)([\w-]+/src/.*)$", path)
    return match.group(1) if match else path


def is_formal(path):
    return path.endswith("/formal.rs") or "/formal/" in path


def type_name(ty, paths):
    """The type's path within its crate, as rustdoc's `paths` gives it."""
    if isinstance(ty, dict):
        if "resolved_path" in ty:
            resolved = ty["resolved_path"]
            path = paths.get(str(resolved.get("id")), {}).get("path")
            return "::".join(path[1:]) if path else resolved["path"]
        if "borrowed_ref" in ty:
            return type_name(ty["borrowed_ref"]["type"], paths)
        if "generic" in ty:
            return ty["generic"]
    return "?"


def entrypoints(doc, prefix):
    """Public functions and methods of the crate: (name, file, begin, end, kind)."""
    index = doc["index"]
    paths = doc["paths"]
    owner = {}
    for item in index.values():
        inner = item["inner"]
        if "impl" in inner:
            imp = inner["impl"]
            if imp["is_synthetic"] or imp["blanket_impl"] is not None:
                continue
            trait = imp["trait"]["path"] if imp["trait"] else None
            for child in imp["items"]:
                owner[child] = (type_name(imp["for"], paths), trait)
        elif "trait" in inner:
            path = paths.get(str(item["id"]), {}).get("path")
            for child in inner["trait"]["items"]:
                owner[child] = ("::".join(path[1:]) if path else item["name"], "<default>")
    out = []
    for key, item in index.items():
        if item["crate_id"] != 0 or "function" not in item["inner"] or not item.get("span"):
            continue
        if not item["inner"]["function"]["has_body"]:
            continue
        span = item["span"]
        if item["id"] in owner or int(key) in owner:
            ty, trait = owner.get(item["id"], owner.get(int(key)))
            if trait is not None and trait.split("::")[-1] in SKIPPED_TRAITS:
                continue
            if trait is None and item["visibility"] != "public":
                continue
            if trait is None:
                name, kind = f"{ty}::{item['name']}", "method"
            elif trait == "<default>":
                name, kind = f"{ty}::{item['name']}", "trait default"
            else:
                name, kind = f"<{ty} as {trait}>::{item['name']}", "trait impl"
            module = ""
        else:
            if item["visibility"] != "public":
                continue
            path = paths.get(key, paths.get(str(item["id"]), {})).get("path")
            name = "::".join(path[1:]) if path else item["name"]
            kind = "function"
        out.append((name, norm(span["filename"]), span["begin"][0], span["end"][0], kind))
    return out


def best(candidates, lo, hi):
    """The graph node among `candidates` whose span best fits lines `lo..=hi`."""
    fitting = [
        (min(n_hi, hi) - max(n_lo, lo), -(n_hi - n_lo), node)
        for node, n_lo, n_hi in candidates
        if n_lo <= hi and n_hi >= lo
    ]
    return max(fitting)[2] if fitting else None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--rustdoc", required=True)
    parser.add_argument("--graph", required=True)
    parser.add_argument("--claims", nargs="+", required=True)
    parser.add_argument("--only", default="", help="report entrypoints under this file prefix")
    parser.add_argument("--json", help="write the per-entrypoint details here")
    parser.add_argument(
        "--crate", default="commonware_storage", help="the crate the graph and rustdoc describe"
    )
    args = parser.parse_args()

    graph = json.load(open(args.graph))
    nodes = graph["nodes"]
    succ = collections.defaultdict(list)
    for caller, callee, how in graph["edges"]:
        succ[caller].append((callee, how))
    by_file = collections.defaultdict(list)
    for i, node in enumerate(nodes):
        if node["body"] and "file" in node:
            by_file[norm(node["file"])].append((i, node["lo"], node["hi"]))
    fn_by_file = {
        f: [c for c in cs if nodes[c[0]]["kind"] in ("Fn", "AssocFn")] for f, cs in by_file.items()
    }

    # The proved functions: graph nodes of production files that a claim reaches.
    proved = collections.defaultdict(set)
    unmatched = set()
    for tsv in args.claims:
        for line in open(tsv):
            fields = line.rstrip("\n").split("\t")
            if len(fields) != 6:
                continue
            claim, _, rust, file, lo, hi = fields
            file = norm(file)
            if is_formal(file):
                continue
            node = best(by_file.get(file, []), int(lo), int(hi))
            if node is None:
                unmatched.add((rust, file, lo))
            else:
                proved[node].add(claim)

    # Nodes that reach a proved function.
    pred = collections.defaultdict(list)
    for caller, callee, _ in graph["edges"]:
        pred[callee].append(caller)
    leads = set(proved)
    stack = list(proved)
    while stack:
        n = stack.pop()
        for p in pred[n]:
            if p not in leads:
                leads.add(p)
                stack.append(p)

    local = lambda n: nodes[n]["crate"] == args.crate and nodes[n]["body"]
    results = []
    for name, file, lo, hi, kind in entrypoints(json.load(open(args.rustdoc)), args.only):
        if args.only and not file.startswith(args.only):
            continue
        entry = best(fn_by_file.get(file, []), lo, hi)
        if entry is None:
            results.append({"entry": name, "file": f"{file}:{lo}", "kind": kind, "matched": False})
            continue
        seen = {entry}
        stack = [entry]
        assumed = set()
        escapes = set()
        while stack:
            n = stack.pop()
            for m, how in succ[n]:
                if n in proved:
                    # Inside proved code: follow only proved callees. Dispatch targets are the
                    # claims' assumptions; any other local body would be code the proof skipped.
                    if how == "dispatch":
                        assumed.add(m)
                        continue
                    if m not in proved:
                        if local(m):
                            escapes.add(m)
                        continue
                if m not in seen:
                    seen.add(m)
                    stack.append(m)
        reached = [n for n in seen if n in proved]
        glue = [n for n in seen if n not in proved and n in leads and local(n)]
        other = [n for n in seen if n not in proved and n not in leads and local(n)]
        results.append({
            "entry": name,
            "file": f"{file}:{lo}",
            "kind": kind,
            "matched": True,
            "proved": sorted(nodes[n]["name"] for n in reached),
            "claims": sorted({c for n in reached for c in proved[n]}),
            "glue": sorted(nodes[n]["name"] for n in glue),
            "assumed": sorted(nodes[n]["name"] for n in assumed),
            "escapes": sorted(nodes[n]["name"] for n in escapes),
            "other_unproved": len(other),
        })

    if args.json:
        json.dump(results, open(args.json, "w"), indent=1)
    matched = [r for r in results if r["matched"]]
    touching = [r for r in matched if r["proved"]]
    print(f"entrypoints: {len(results)} ({len(results) - len(matched)} not found in the call graph)")
    print(f"reaching a proved function: {len(touching)}")
    print(f"proved production functions: {len(proved)}")
    for n in sorted(proved, key=lambda n: nodes[n]["name"]):
        print(f"  {nodes[n]['name']}  [{', '.join(sorted(proved[n]))}]")
    if unmatched:
        print(f"claim definitions without a graph node (constants, or bodies MIR lacks): {len(unmatched)}")
        for rust, file, lo in sorted(unmatched):
            print(f"  {rust} ({file}:{lo})")
    print()
    for r in sorted(touching, key=lambda r: (len(r["glue"]), r["entry"])):
        print(f"{r['entry']}  ({r['kind']}, {r['file']})")
        print(f"  proved: {', '.join(r['proved'])}")
        print(f"  glue ({len(r['glue'])}): {', '.join(r['glue'][:12])}{' ...' if len(r['glue']) > 12 else ''}")
        print(f"  assumed ({len(r['assumed'])}): {', '.join(r['assumed'])}")
        if r["escapes"]:
            print(f"  unproved bodies called from proved code: {', '.join(r['escapes'])}")
        print(f"  other unproved reached: {r['other_unproved']}")


if __name__ == "__main__":
    sys.exit(main())
