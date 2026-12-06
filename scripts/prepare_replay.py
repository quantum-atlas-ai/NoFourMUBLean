#!/usr/bin/env python3
"""Materialize the archived source-only Lake projects beside their relative dependencies."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import tarfile
from tempfile import TemporaryDirectory

JOINT = "sc175-upper-four-source-joint-70cd56c9"
PROJECTS = {
    JOINT,
    "sc175-upper-shared-geometry",
    "sc175-light-qa",
    "sc175-light-tail-replay",
    "sc175-pure-edge-arithmetic",
    "group00-geometry-qa",
}

# Published inputs in archive/replay-20261205's sc175-all-continuous-cover-inputs-v2.
SC175_INPUTS = {
    "sc175-light-qa/KernelAtlas/SC175Replay/AllRootChecks.lean":
        "98a853196f1237d6acb4ccdfd5fde1ba1302c7c6337fc7bd909c266fe51e9918",
    "sc175-upper-shared-geometry/SC175Consumer/AllAtBars.lean":
        "95be31806e52951effb2752297518a0a3e609c996b3cc07c8ad2210818a6741e",
}


def cap2346_overlays(formalization, snapshot):
    """Restore the recorded source delta against the archived 2346 project."""
    record = json.loads((formalization / "cap2346-wholeball-sources-20261205.json").read_text())
    packed = (formalization / record["archive"]).read_bytes()
    if hashlib.sha256(packed).hexdigest() != record["archive_sha256"]:
        raise ValueError("SHA-256 mismatch in Cap2346 source archive")

    project = Path("group00-geometry-qa")
    overlays = {}
    with tarfile.open(fileobj=io.BytesIO(packed), mode="r:gz") as archive:
        if sorted(archive.getnames()) != sorted(record["contents"]):
            raise ValueError("unexpected modules in Cap2346 source archive")
        for member in archive:
            rel = Path(member.name)
            if not member.isfile() or not rel.is_relative_to("MUB6Joint/PilotBox") or ".." in rel.parts:
                raise ValueError(f"invalid Cap2346 source path: {member.name}")
            expected = record["contents"][member.name]
            original = snapshot / project / rel
            before = hashlib.sha256(original.read_bytes()).hexdigest() if original.exists() else None
            if before not in (expected["archived_source_sha256"], expected["source_sha256"]):
                raise ValueError(f"unexpected archived input: {original}")
            with archive.extractfile(member) as src:
                data = src.read()
            if hashlib.sha256(data).hexdigest() != expected["source_sha256"]:
                raise ValueError(f"SHA-256 mismatch in Cap2346 source: {rel}")
            overlays[project / rel] = data
    return overlays


def checked_overlays(main_repo, snapshot):
    """Bind each recorded source to its consuming project's Lake path."""
    inputs = snapshot / "sc175-all-continuous-cover-inputs-v2"
    sources = [(inputs / Path(dest).name, Path(dest), sha) for dest, sha in SC175_INPUTS.items()]

    formalization = main_repo / "pursuits/mub6/formalization"
    geometry = Path("sc175-upper-shared-geometry")
    seed1 = formalization / "seed1-physical-20261205" / geometry
    exclusion = Path("KernelAtlas/Seed1Check/PhysicalPairs/Exclusion.lean")
    # The seed 1 mirror keeps modules at its root; KernelAtlasGeometry uses kernel_atlas/lean.
    sources.extend([
        (seed1 / "lakefile.toml", geometry / "lakefile.toml",
         "a92070c52d87eb87a0622e76d694f0a57cdb5fce745d7704a834a9d805f86287"),
        (seed1 / exclusion, geometry / "kernel_atlas/lean" / exclusion,
         "2cbd0892c62ba3665e0727c538bcae338f5935f884fa27587da90cf101a6fd96"),
    ])

    mixed = Path("MUB6Joint/Mixed")
    mirror = formalization / "joint" / mixed
    sources.append((mirror / "ChartDeterminant.lean", Path(JOINT) / mixed / "ChartDeterminant.lean",
                    "5c6ada75d8d527eccfd4701aa55a865430ad835fa5ae7a8d9a53603084926945"))
    receipt = json.loads((mirror / "MANIFEST.json").read_text())
    joint = snapshot / JOINT
    packages = json.loads((joint / "lake-manifest.json").read_text())["packages"]
    pins = {dep["name"]: dep["rev"] for dep in packages if dep["type"] == "git"}
    toolchain = (joint / "lean-toolchain").read_text().strip()
    if pins.get("Qatlib") != receipt["qatlib_revision"] or toolchain != receipt["lean_toolchain"]:
        raise ValueError("Fourier mirror and joint project have different pins")
    expected = {f"Group{i:02d}FromCheckedRoots.lean" for i in range(25)}
    expected.update(f"ChartRows/Group{i:02d}.lean" for i in range(25))
    files = receipt["files"]
    if len(files) != len(expected) or {row["path"] for row in files} != expected:
        raise ValueError("expected exactly the 25 Fourier chart and consumer pairs")
    for row in files:
        rel = mixed / row["path"]
        sources.append((mirror / row["path"], Path(JOINT) / rel, row["sha256"]))

    overlays = cap2346_overlays(formalization, snapshot)
    for source, dest, sha in sources:
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise ValueError(f"SHA-256 mismatch: {source}")
        overlays[dest] = data
    return overlays


def lake_project_paths(text, path):
    """Change only the archived path dependency on the old OQ checkout."""
    pattern = r'(name\s*=\s*"QatlibOpenQuestions"\s*\npath\s*=\s*)"[^"\n]+"'
    return re.sub(pattern, lambda match: match[1] + json.dumps(path), text)


def relocate_projects(main_repo, output):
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
        for filename in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            if not (snapshot / name / filename).is_file():
                parser.error(f"missing archived input: {snapshot / name / filename}")

    try:
        overlays = checked_overlays(main_repo, snapshot)
        output.parent.mkdir(parents=True, exist_ok=True)
        # A sibling keeps relocated path dependencies valid after the atomic rename.
        with TemporaryDirectory(prefix=f".{output.name}-", dir=output.parent) as scratch:
            stage = Path(scratch)
            for name in sorted(PROJECTS):
                shutil.copytree(snapshot / name, stage / name)
            for dest, data in overlays.items():
                target = stage / dest
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
            relocate_projects(main_repo, stage)
            stage.rename(output)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(output / JOINT)


if __name__ == "__main__":
    main()
