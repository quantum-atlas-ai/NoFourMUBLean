#!/usr/bin/env python3
"""Compare the local Lean source closure of Cap2346 WholeBall in two Group00 projects."""

import hashlib
import json
import re
import sys
from pathlib import Path

START = "MUB6Joint.PilotBox.Cap2346AffineResidual.WholeBall"
LOCAL_PREFIXES = ("MUB6Joint.", "QatlibOpenQuestions.")
IMPORTS = re.compile(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)")


def strip_lean_comments(line, depth):
    code, index = [], 0
    while index < len(line):
        if depth:
            if line.startswith("-/", index):
                depth -= 1
                index += 2
            elif line.startswith("/-", index):
                depth += 1
                index += 2
            else:
                index += 1
            continue
        if line.startswith("--", index):
            break
        if line.startswith("/-", index):
            code.append(" ")
            depth, index = 1, index + 2
            continue
        code.append(line[index])
        index += 1
    return "".join(code), depth


def header_imports(path):
    imports, depth = [], 0
    with path.open("r", encoding="utf-8") as source:
        for raw_line in source:
            line, depth = strip_lean_comments(raw_line.rstrip("\n"), depth)
            line = line.strip()
            if not line or line in {"module", "prelude"}:
                continue
            match = IMPORTS.fullmatch(line)
            if match is None:
                if re.match(r"(?:(?:public|private|meta)\s+)*import\b", line):
                    raise ValueError(f"unsupported import in {path}: {line}")
                break
            imports.append(match.group(1))
    return imports


def traverse_reference(reference_root):
    pending = [START]
    seen = set()
    found = {}
    missing = []
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        relative_path = Path(*module.split(".")).with_suffix(".lean")
        path = reference_root / relative_path
        if not path.is_file():
            missing.append(module)
            continue
        found[module] = (path, relative_path)
        pending.extend(dep for dep in header_imports(path) if dep.startswith(LOCAL_PREFIXES))
    return found, sorted(missing)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def chunk_count(modules, prefix):
    return sum(1 for name in modules if re.fullmatch(re.escape(prefix) + r"\.Chunk\d+", name))


def compare_candidate(candidate_root, reference_modules):
    missing, changed = [], []
    for module in sorted(reference_modules):
        reference_path, relative_path = reference_modules[module]
        candidate_path = candidate_root / relative_path
        if not candidate_path.is_file():
            missing.append(relative_path.as_posix())
        elif sha256(reference_path) != sha256(candidate_path):
            changed.append(relative_path.as_posix())
    return missing, changed


def main():
    if len(sys.argv) != 3:
        print(f"usage: {sys.argv[0]} REFERENCE CANDIDATE", file=sys.stderr)
        return 2
    try:
        reference_modules, reference_missing = traverse_reference(Path(sys.argv[1]))
    except (OSError, ValueError) as error:
        print(f"failed to read reference: {error}", file=sys.stderr)
        return 2
    if reference_missing:
        print(json.dumps({"error": "reference source missing", "reference_missing": reference_missing}, sort_keys=True, indent=2))
        return 2
    modules = sorted(reference_modules)
    missing, changed = compare_candidate(Path(sys.argv[2]), reference_modules)
    result = {
        "reference_module_count": len(modules),
        "missing": missing,
        "changed": changed,
        "chunk_counts": {
            "Cap2346AffineResidual": chunk_count(modules, "MUB6Joint.PilotBox.Cap2346AffineResidual"),
            "Cap2346Subdiv": chunk_count(modules, "MUB6Joint.PilotBox.Cap2346Subdiv"),
        },
        "reachable": {
            "MUB6Joint.Mixed.Group00Charts": "MUB6Joint.Mixed.Group00Charts" in reference_modules,
            "MUB6Joint.SideSigns.Native": "MUB6Joint.SideSigns.Native" in reference_modules,
        },
    }
    print(json.dumps(result, sort_keys=True, indent=2))
    return 1 if missing or changed else 0


if __name__ == "__main__":
    raise SystemExit(main())
