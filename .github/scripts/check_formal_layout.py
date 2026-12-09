#!/usr/bin/env -S uv run -s

# /// script
# requires-python = ">=3.9"
# dependencies = []
# ///
"""
Check that formal modules follow one file layout.

Background
----------
A formal module states, in Rust, the claims that verification/ proves in Lean: a formal.rs
beside the code under proof, with its files in formal/. A verification crate compiles it
unchanged through #[path], and Aeneas names every extracted function after its module path, so
the layout is also how the proofs name what they prove. These rules keep every target organised
the same way (see verification/README.md).

Rules
-----
1. A formal/ directory sits beside a formal.rs that declares its files, and a formal.rs has a
   formal/ directory beside it.
2. The files of formal/ are named for their role: claims.rs (required unless environment.rs is
   the only file), and optionally attacker.rs, environment.rs, fuzz.rs and tests.rs.
3. A file that outgrows itself becomes a directory of the same name beside it: environment.rs
   declares the files of environment/, which are named for what they hold, such as
   environment/model.rs (never environment_model.rs).
4. Every file is declared by its parent as #[path = "<parent>/<name>.rs"] mod <name>;, so a
   file's name is its module's name. No mod.rs, no undeclared file, and no file module without
   #[path] (the verification crates need it).
5. Names are snake_case.

Usage
-----
  ./check_formal_layout.py [ROOT]
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROLES = ("claims", "attacker", "environment", "fuzz", "tests")
REQUIRED = ("claims",)
NAME = re.compile(r"^[a-z][a-z0-9]*(_[a-z0-9]+)*$")
# Outer attributes, then a file module declaration `mod name;`.
DECLARATION = re.compile(
    r"((?:#\[[^\]]*\]\s*)*)(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;"
)
PATH = re.compile(r'#\[path\s*=\s*"([^"]*)"\]')


def git(root: Path, *args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=root, check=True, capture_output=True, text=True
    ).stdout


def source_files(root: Path) -> list[Path]:
    """Rust files that git tracks or would track, outside verification/."""
    out = git(root, "ls-files", "--cached", "--others", "--exclude-standard", "--", "*.rs")
    return [
        root / line
        for line in out.splitlines()
        if not line.startswith("verification/") and (root / line).is_file()
    ]


def declarations(path: Path) -> list[tuple[str, str | None]]:
    """The file modules that path declares: (module name, its #[path] or None)."""
    text = "\n".join(line.split("//", 1)[0] for line in path.read_text().splitlines())
    found = []
    for match in DECLARATION.finditer(text):
        attrs, name = match.groups()
        paths = PATH.findall(attrs)
        found.append((name, paths[-1] if paths else None))
    return found


class Checker:
    def __init__(self, root: Path):
        self.root = root
        self.problems: list[str] = []

    def rel(self, path: Path) -> str:
        return path.relative_to(self.root).as_posix()

    def report(self, path: Path, message: str):
        self.problems.append(f"{self.rel(path)}: {message}")

    def directory(self, parent: Path, directory: Path, top: bool):
        """Check directory, whose files parent (the .rs file beside it) declares."""
        roles = ", ".join(ROLES)
        files = {}
        for entry in sorted(directory.iterdir()):
            if entry.is_dir():
                if not (directory / f"{entry.name}.rs").is_file():
                    self.report(entry, f"no {entry.name}.rs beside it to declare its files")
                elif top and entry.name not in ROLES:
                    self.report(entry, f"directory of a file that is not a role ({roles})")
            elif entry.suffix != ".rs":
                self.report(entry, "not a Rust file")
            elif entry.stem == "mod":
                self.report(entry, f"use {directory.name}.rs beside the directory, not mod.rs")
            elif not NAME.match(entry.stem):
                self.report(entry, "name is not snake_case")
            else:
                files[entry.stem] = entry
                if top and entry.stem not in ROLES:
                    role = next((r for r in ROLES if entry.stem.startswith(r + "_")), None)
                    hint = f"; move it to {role}/{entry.stem[len(role) + 1:]}.rs" if role else ""
                    self.report(entry, f"not a role ({roles}){hint}")
        # A module with only an environment, such as the shared hash model, has no claims.
        if top and set(files) != {"environment"}:
            for role in REQUIRED:
                if role not in files:
                    self.report(directory, f"missing {role}.rs")

        declared = set()
        for name, value in declarations(parent):
            expected = f"{directory.name}/{name}.rs"
            if value is None:
                self.report(parent, f'mod {name}; needs #[path = "{expected}"]')
            elif value != expected:
                self.report(parent, f'mod {name} has #[path = "{value}"], expected "{expected}"')
            elif name in declared:
                self.report(parent, f"declares mod {name} twice")
            else:
                declared.add(name)
                if name not in files:
                    self.report(parent, f"declares {expected}, which does not exist")
        for stem, file in files.items():
            if stem not in declared:
                self.report(file, f"not declared by {self.rel(parent)}")

        for stem, file in files.items():
            nested = directory / stem
            if nested.is_dir():
                self.directory(file, nested, False)
            else:
                for name, _ in declarations(file):
                    self.report(file, f"declares mod {name} but has no {stem}/ directory")


def main() -> int:
    start = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
    root = Path(git(start, "rev-parse", "--show-toplevel").strip())
    checker = Checker(root)
    files = source_files(root)

    modules = sorted(p for p in files if p.name == "formal.rs")
    directories = set()
    for path in files:
        parts = path.relative_to(root).parts[:-1]
        if "formal" in parts:
            directories.add(root.joinpath(*parts[: parts.index("formal") + 1]))
    for directory in sorted(directories):
        if not (directory.parent / "formal.rs").is_file():
            checker.report(directory, "no formal.rs beside it")
    for module in modules:
        directory = module.parent / "formal"
        if directory.is_dir():
            checker.directory(module, directory, True)
        else:
            checker.report(module, "no formal/ directory beside it")

    for problem in checker.problems:
        print(problem, file=sys.stderr)
    if checker.problems:
        print(
            f"{len(checker.problems)} formal layout problem(s); see verification/README.md",
            file=sys.stderr,
        )
        return 1
    print(f"{len(modules)} formal modules follow the layout")
    return 0


if __name__ == "__main__":
    sys.exit(main())
