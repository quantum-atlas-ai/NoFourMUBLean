#!/usr/bin/env python3
"""Materialize the archived source-only Lake projects beside their relative dependencies."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil

PROJECTS = {
    "sc175-upper-four-source-joint-70cd56c9",
    "sc175-upper-shared-geometry",
    "sc175-light-qa",
    "sc175-light-tail-replay",
    "sc175-pure-edge-arithmetic",
    "group00-geometry-qa",
}


def lake_project_paths(text, path):
    """Change only the archived path dependency on the old OQ checkout."""
    pattern = r'(name\s*=\s*"QatlibOpenQuestions"\s*\npath\s*=\s*)"[^"\n]+"'
    return re.sub(pattern, lambda match: match[1] + json.dumps(path), text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="worktree of archive/replay-20261205")
    parser.add_argument("--output", type=Path, default=Path(".replay/work"))
    args = parser.parse_args()

    main_repo = Path(__file__).resolve().parents[1]
    snapshot = args.archive.resolve() / "replay-snapshot" / "work"
    output = args.output.resolve()
    if output.exists():
        parser.error(f"output already exists: {output}")
    for name in sorted(PROJECTS):
        project = snapshot / name
        for filename in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            if not (project / filename).is_file():
                parser.error(f"missing archived input: {project / filename}")

    for name in sorted(PROJECTS):
        shutil.copytree(snapshot / name, output / name)

    for name in sorted(PROJECTS):
        target = output / name
        new_oq = os.path.relpath(main_repo, target)
        lakefile = target / "lakefile.toml"
        config = lakefile.read_text()
        fixed = lake_project_paths(config, new_oq)
        if config != fixed:
            lakefile.write_text(fixed)

        manifest = target / "lake-manifest.json"
        locked = json.loads(manifest.read_text())
        for dep in locked["packages"]:
            if dep["type"] != "path":
                continue
            if dep["name"] == "QatlibOpenQuestions":
                dep["dir"] = new_oq
            if not (target / dep["dir"]).is_dir():
                raise ValueError(f"unresolved local dependency {dep['name']} in {name}")
        manifest.write_text(json.dumps(locked, indent=2) + "\n")
    print(output / "sc175-upper-four-source-joint-70cd56c9")


if __name__ == "__main__":
    main()
