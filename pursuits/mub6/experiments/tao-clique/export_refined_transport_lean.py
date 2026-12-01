"""Generate the source-bound tables or a requested original candidate interval for Tao refinements."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path

from export_m12_transport_lean import pack, table
from refined_transport import LEVELS, RefinedLevel, fixed_sources


def load_level(directory, m):
    expected = {
        r["M"]: r
        for r in json.loads((directory / "refined-transport.json").read_bytes())
    }[m]
    packed = (directory / expected["filename"]).read_bytes()
    raw = gzip.decompress(packed)
    if (
        hashlib.sha256(packed).hexdigest() != expected["gzip_sha256"]
        or hashlib.sha256(raw).hexdigest() != expected["raw_sha256"]
    ):
        raise ValueError("changed original candidate inventory")
    return RefinedLevel.decode(raw)


def data_source(directory):
    _, profiles = fixed_sources()
    lines = [
        "module",
        "",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedTransport",
        "",
        "/-!",
        "# Genuine retained parents, refined survivors and canonical Tao profiles, levels 24–96",
        "",
        "oq_supports: mub6",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace QatlibOpenQuestions.MUB6.TaoRefined",
        "",
    ]
    parent = "TaoM12.unpack TaoM12.retainedWords 18"
    for m in LEVELS:
        level = load_level(directory, m)
        width = (m**5 - 1).bit_length()
        codes = [r[0] for r in profiles[m]["profiles"]]
        for name, values in [(f"kept{m}", level.retained), (f"profile{m}", codes)]:
            lines.extend(
                [f"def {name} : Array (Array Nat) :=", table(pack(values, width)), ""]
            )
        lines.extend(
            [
                f"def level{m} : Level :=",
                f"  ⟨{m}, {len(level.parents)}, {len(level.retained)}, {len(codes)},",
                f"    {parent}, TaoM12.unpack kept{m} {width}, TaoM12.unpack profile{m} {width}⟩",
                "",
            ]
        )
        parent = f"level{m}.keptCode"
    lines.extend(
        [
            "/-- Levels reuse exactly the preceding retained function, including its original index order. -/",
            "theorem parent_links (i : Nat) : level48.parentCode i = level24.keptCode i ∧",
            "    level96.parentCode i = level48.keptCode i := ⟨rfl, rfl⟩",
            "",
            "theorem initial_link (i : Fin 24240) : level24.parentCode i.val = TaoM12.retainedId i := rfl",
            "",
            "end QatlibOpenQuestions.MUB6.TaoRefined",
            "",
        ]
    )
    return "\n".join(lines)


def segment(state, start, end, step):
    if not 0 <= start < end <= len(state.entries) or step <= 0:
        raise ValueError("range falls outside original enumeration")
    m = state.m
    name = f"M{m}Range{start}to{end}"
    lines = [
        f"namespace {name}",
        "",
        "def entries : Array (Array Nat) :=",
        table(pack(state.entries[start:end], 27)),
        "",
        f"def record (n : Nat) : Nat := TaoM12.unpack entries 27 (n-{start})",
        "",
        f"private def good (n : Nat) : Bool := checkEntry level{m} n (record n)",
        "",
    ]
    groups = [(i, min(step, end - i)) for i in range(start, end, step)]
    for i, length in groups:
        lines.extend(
            [
                f"private theorem ok{i} : checkRange {i} good {length} = true := by decide +kernel",
                "",
            ]
        )

    def join(i, j):
        if i + 1 == j:
            return f"ok{groups[i][0]}"
        k = (i + j) // 2
        lo = groups[i][0]
        mid = groups[k][0]
        hi = sum(groups[j - 1])
        return f"(checked_append {lo} good {mid - lo} {hi - mid}\n    {join(i, k)} {join(k, j)})"

    lines.extend(
        [
            f"private theorem verified : checkRange {start} good {end - start} = true :=",
            "  " + join(0, len(groups)),
            "",
            f"theorem all_originals (n : Nat) (hlo : {start} ≤ n) (hhi : n < {end}) : Classified level{m} n := by",
            "  apply classified_of_checked (r := record n)",
            f"  exact checked_at {start} good verified n hlo hhi",
            "",
            "run_cmd do",
            "  for a in ← Lean.collectAxioms ``all_originals do",
            '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"',
            "",
            f"end {name}",
            "",
        ]
    )
    return "\n".join(lines)


def lean_file(parts):
    return "\n".join(
        [
            "module",
            "",
            "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedTables",
            "import Lean.Util.CollectAxioms",
            "",
            "/-!",
            "# Original-index candidate ranges for the higher Tao refinements",
            "",
            "oq_supports: mub6",
            "-/",
            "",
            "@[expose] public section",
            "set_option autoImplicit false",
            "set_option warningAsError true",
            "set_option maxRecDepth 20000",
            "set_option maxHeartbeats 1000000",
            "",
            "namespace QatlibOpenQuestions.MUB6.TaoRefined",
            "",
            "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
            "",
            *parts,
            "",
            "end QatlibOpenQuestions.MUB6.TaoRefined",
            "",
        ]
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    sub = cli.add_subparsers(dest="kind", required=True)
    d = sub.add_parser("data")
    d.add_argument("output", type=Path)
    d = sub.add_parser("pilot")
    d.add_argument("output", type=Path)
    d.add_argument("--size", type=int, default=512)
    d = sub.add_parser("shard")
    d.add_argument("level", type=int, choices=LEVELS)
    d.add_argument("start", type=int)
    d.add_argument("stop", type=int)
    d.add_argument("output", type=Path)
    d.add_argument("--step", type=int, default=256)
    a = cli.parse_args()
    if a.kind == "data":
        src = data_source(a.directory)
    elif a.kind == "pilot":
        src = lean_file(
            [segment(load_level(a.directory, m), 0, a.size, 256) for m in LEVELS]
        )
    else:
        src = lean_file(
            [segment(load_level(a.directory, a.level), a.start, a.stop, a.step)]
        )
    a.output.write_text(src)
