"""Prepare a single Lean source check when local OQ module artifacts are unavailable."""

import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
IMPORT = re.compile(r"^(?:public )?import ([A-Za-z_][A-Za-z_0-9'.]*(?:\.[A-Za-z_0-9']+)*)\s*$")
HEADERS = {"module", "public section", "@[expose] public section"}


def local_module(name):
    rel = Path(*name.split(".")).with_suffix(".lean")
    if name.startswith("QatlibOpenQuestions."):
        return ROOT / rel
    if name.startswith("QatlibOpenQuestionsTests."):
        return ROOT / "verification" / rel
    return None


def assemble(targets):
    external = set()
    visited = set()
    active = set()
    sections = []

    def visit(path):
        path = path.resolve()
        if path in visited:
            return
        if path in active:
            raise ValueError(f"import cycle through {path}")
        active.add(path)
        raw = path.read_bytes()
        body = []
        for line in raw.decode().splitlines():
            imp = IMPORT.fullmatch(line)
            if imp:
                dep = local_module(imp[1])
                if dep is None:
                    external.add(imp[1])
                else:
                    visit(dep)
            elif line.startswith(("import ", "public import ")):
                raise ValueError(f"unsupported import in {path.name}: {line}")
            elif line.strip() not in HEADERS:
                body.append(line)
        active.remove(path)
        visited.add(path)
        name = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path.name
        sections.append("\n".join([f"-- {name}  sha256={hashlib.sha256(raw).hexdigest()}",
                                   "section", *body, "end", ""]))

    for target in targets:
        visit(target)
    return "\n".join(["module", "", *(f"public import {m}" for m in sorted(external)),
                      "", "@[expose] public section", "", *sections])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("targets", type=Path, nargs="+")
    a = p.parse_args()
    # Assemble before touching the output so a missing input cannot truncate a prior result.
    src = assemble(a.targets)
    a.output.parent.mkdir(parents=True, exist_ok=True)
    a.output.write_text(src)
