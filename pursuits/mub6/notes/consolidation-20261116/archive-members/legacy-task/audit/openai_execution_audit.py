"""Read-only checks of the pinned OpenAI global MUB6 evidence format.

Source: build/sections/execution.tex at fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb.
This is an independent structural/provenance auditor, NOT the original runner,
NOT the geometric or binary64 proof, and NOT a new global search implementation.
"""
from __future__ import annotations
import argparse
import json
import math
import os
import re
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import BinaryIO, Iterator, Sequence

MAX_RECORDS = 2_000_000
SCALARS = ("C", "n0", "id", "ort", "hor", "mnorm", "froot", "r")
CODE = ("seed.cpp", "covout.cpp", "ub.cpp", "patchx.cpp", "atlas.cpp",
        "stageB.cpp", "stageC.cpp", "proof_run.py", "extraction.json")
REQUIRED = tuple("verification/code/" + f for f in CODE) + (
    "verification/computation/README.md", "verification/REPRODUCE.md")

class AuditError(ValueError):
    """A mandatory evidence invariant failed; never an exclusion result."""

@dataclass(frozen=True)
class Record:
    k: int
    raw: bytes
    radius: float


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditError(message)


def _exact(f: BinaryIO, n: int, label: str) -> bytes:
    data = f.read(n)
    _require(len(data) == n, f"truncated {label}: expected {n} bytes, got {len(data)}")
    return data


def _signature(st: os.stat_result) -> tuple[int, int, int, int]:
    return st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns


def records(path: Path, limit: int = MAX_RECORDS) -> Iterator[Record]:
    """Fully consume this iterator to validate count, exact EOF and stable input.

    Only layout/ranges are checked; stored Root inequalities are NOT certified.
    At most one 3236-byte record is held by the parser, not an entire archive.
    """
    with Path(path).open("rb") as f:
        before = _signature(os.fstat(f.fileno()))
        count = struct.unpack("<Q", _exact(f, 8, "count"))[0]
        _require(count <= limit, f"record cap exceeded: {count} > {limit}")
        _require(8 + 356 * count <= before[2] <= 8 + 3236 * count,
                 "declared count incompatible with file length")
        for index in range(count):
            kraw = _exact(f, 4, f"record {index} dimension")
            k = struct.unpack("<i", kraw)[0]
            _require(0 <= k <= 10, f"invalid Root dimension {k} at {index}")
            n = 44 + 36 * k
            data = _exact(f, 8 * n, f"record {index} body")
            values = struct.unpack(f"<{n}d", data)
            _require(all(math.isfinite(x) for x in values), f"nonfinite field at {index}")
            _require(all(abs(x) <= 4 for x in values[:36]), f"phase guard at {index}")
            constants = values[-8:]
            for name, value in zip(SCALARS, constants):
                _require(value >= 0, f"negative {name} at {index}")
            yield Record(k, kraw + data, constants[-1])
        _require(not f.read(1), "extra bytes after declared records")
        _require(_signature(os.fstat(f.fileno())) == before, "input changed while reading")
        _require(_signature(Path(path).stat()) == before, "input path replaced while reading")


def record_count(path: Path) -> int:
    return sum(1 for _ in records(path))


def _count(value: int, name: str) -> None:
    _require(type(value) is int and value >= 0, f"invalid {name}: {value!r}")


def failure_subsequence(parent: Path, bad: Path, part: int = 0, parts: int = 1) -> tuple[int, int]:
    """Check unchanged ordered failures, respecting multiplicity and the assigned modulo part."""
    _require(type(parts) is int and parts > 0, "invalid parts")
    _require(type(part) is int and 0 <= part < parts, "invalid part")
    wanted = records(bad)
    assigned = matched = 0
    try:
        next_bad = next(wanted, None)
        for index, rec in enumerate(records(parent)):
            if index % parts != part:
                continue
            assigned += 1
            if next_bad is not None and rec.raw == next_bad.raw:
                matched += 1
                next_bad = next(wanted, None)
        _require(next_bad is None, "bad records are not an unchanged ordered input subsequence")
    finally:
        wanted.close()
    return assigned, matched


@dataclass(frozen=True)
class CRun:
    """Explicit parsed evidence; not a purported original JSON/status schema."""
    bad_file: Path
    exit_code: int
    done: int
    categories: tuple[int, int, int, int]  # uncapped candidate, graph cap, bins, clustering


def check_c_run(parent: Path, run: CRun, part: int = 0, parts: int = 1,
                final: bool = False) -> int:
    _count(run.done, "done")
    _require(type(run.exit_code) is int and run.exit_code in (0, 1), "unexpected C exit")
    _require(len(run.categories) == 4, "missing C failure category")
    for value in run.categories:
        _count(value, "C failure category")
    assigned, bad = failure_subsequence(parent, run.bad_file, part, parts)
    _require(run.done == assigned, "C done count does not cover its assigned inputs")
    _require(sum(run.categories) == bad, "C categories do not equal saved failures")
    _require(run.exit_code == int(bad > 0), "C exit disagrees with saved bad count")
    if final:
        _require(bad == 0, "final C remains unresolved")
    return assigned


def check_final_shards(parent: Path, runs: dict[int, CRun]) -> int:
    _require(set(runs) == {0, 1, 2, 3} and all(type(k) is int for k in runs),
             "all four distinct final modulo shards are mandatory")
    _require(len({r.bad_file.resolve() for r in runs.values()}) == 4,
             "final C workers must have distinct output files")
    total = sum(check_c_run(parent, runs[i], i, 4, final=True) for i in range(4))
    _require(total == record_count(parent), "final partition lost or duplicated inputs")
    return total


def check_batches(fine: Path, batches: Sequence[Path], marker_count: int,
                  marker_records: int) -> int:
    """Check original B fine's consecutive batch protocol and only the permitted radius change."""
    _count(marker_count, "marker batch count")
    _count(marker_records, "marker record count")
    _require(marker_count == len(batches), "completion marker batch count mismatch")
    _require(len({p.resolve() for p in batches}) == len(batches), "duplicate batch input")
    original = records(fine)
    total = 0
    radius_bytes = struct.pack("<d", 0.016)
    try:
        for index, path in enumerate(batches):
            _require(path.name == f"f{index}.bin", "nonconsecutive batch name/order")
            local = 0
            for rec in records(path):
                src = next(original, None)
                _require(src is not None, "batches contain records absent from fine input")
                _require(rec.raw[:-8] == src.raw[:-8], "batch changed non-radius source bytes")
                _require(rec.raw[-8:] == radius_bytes, "batch radius is not binary64 .016")
                _require(src.radius <= rec.radius, "batch radius shrinks the represented set")
                total += 1
                local += 1
            _require(1 <= local <= 256, "empty or oversized B batch")
            if index + 1 < len(batches):
                _require(local == 256, "nonterminal B batch is incomplete")
        _require(next(original, None) is None, "batches omit fine records")
    finally:
        original.close()
    _require(total == marker_records, "completion marker record count mismatch")
    return total


def check_fallback_inputs(all_bad: Sequence[Path], argv_bad: Sequence[Path],
                          batch_count: int) -> int:
    """Only nonempty bad files, all of them, in C-locale filename order."""
    _count(batch_count, "initial batch count")
    _require(len(all_bad) == batch_count, "missing initial C output files")
    _require(len({p.resolve() for p in all_bad}) == batch_count, "duplicate C output file")
    indices = []
    nonempty = []
    total = 0
    for path in all_bad:
        match = re.fullmatch(r"bad(0|[1-9][0-9]*)\.bin", path.name)
        _require(match is not None, "unexpected C bad filename")
        indices.append(int(match.group(1)))
        count = record_count(path)
        if count:
            nonempty.append(path)
            total += count
    _require(sorted(indices) == list(range(batch_count)), "missing/duplicate C batch index")
    _require(total <= 8_000_000, "fallback concatenated input cap exceeded")
    expected = sorted(nonempty, key=lambda p: p.name.encode("ascii"))
    _require([p.resolve() for p in argv_bad] == [p.resolve() for p in expected],
             "fallback arguments omit/reorder/duplicate nonempty C failures")
    return total


def check_initial_chain(batches: Sequence[Path], runs: dict[int, CRun],
                        fallback_args: Sequence[Path]) -> tuple[int, int]:
    """Bind EVERY initial C run to its batch before accepting its fallback arguments."""
    _require(set(runs) == set(range(len(batches))) and all(type(k) is int for k in runs),
             "missing/duplicate initial C run index")
    assigned = 0
    all_bad = []
    for i, batch in enumerate(batches):
        _require(batch.name == f"f{i}.bin", "initial C batch order mismatch")
        _require(runs[i].bad_file.name == f"bad{i}.bin", "initial C output identity mismatch")
        assigned += check_c_run(batch, runs[i])
        all_bad.append(runs[i].bad_file)
    bad = check_fallback_inputs(all_bad, fallback_args, len(batches))
    return assigned, bad


def preflight(paper_root: Path) -> dict[str, object]:
    missing = [p for p in REQUIRED if not (paper_root / p).is_file()]
    return {"status": "BLOCKED_MISSING_ORIGINAL_ASSETS" if missing else "PATHS_PRESENT_ONLY",
            "missing": missing, "global_proof_verified": False,
            "scope": "Path preflight only; even complete paths do not validate identities or execution."}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    pf = sub.add_parser("preflight", help="check required original paths; never certify the theorem")
    pf.add_argument("paper_root", type=Path)
    scan = sub.add_parser("records", help="fully check a single Record file's layout/ranges")
    scan.add_argument("path", type=Path)
    ss = sub.add_parser("subsequence", help="check an unchanged ordered C failure subsequence")
    ss.add_argument("parent", type=Path)
    ss.add_argument("bad", type=Path)
    ss.add_argument("--part", type=int, default=0)
    ss.add_argument("--parts", type=int, default=1)
    args = parser.parse_args()
    try:
        if args.command == "preflight":
            result = preflight(args.paper_root)
            print(json.dumps(result, indent=2))
            return 2 if result["missing"] else 0
        result = {"scope": "structural/provenance only", "global_proof_verified": False}
        if args.command == "records":
            result["records"] = record_count(args.path)
        else:
            result["assigned"], result["bad"] = failure_subsequence(args.parent, args.bad, args.part, args.parts)
        print(json.dumps(result, indent=2))
        return 0
    except (AuditError, OSError, struct.error) as exc:
        print(json.dumps({"status": "AUDIT_REJECTED", "error": str(exc), "global_proof_verified": False}))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
