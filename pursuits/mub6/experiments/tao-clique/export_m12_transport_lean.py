"""Export Lean inputs and original-index ranges from the fixed, source-ordered M=12 transport."""

import argparse
import hashlib
import json
from pathlib import Path

from m12_transport import DEFAULT_PROFILES, EXPONENTS, ORDER, PERMS, profile_level, read


def table(values):
    nums = list(map(int, values))
    return (
        "#["
        + ",\n ".join(
            "#[" + ", ".join(hex(x) for x in nums[i : i + 16]) + "]"
            for i in range(0, len(nums), 16)
        )
        + "]"
    )


def pack(values, width, block_size=16):
    vals = list(map(int, values))
    if any(x < 0 or x >= (1 << width) for x in vals):
        raise ValueError("packed value overflows")
    return [
        sum(v << (width * k) for k, v in enumerate(vals[i : i + block_size]))
        for i in range(0, len(vals), block_size)
    ]


def base(data, profiles):
    exponent_codes = [
        sum(int(EXPONENTS[j, c]) << (2 * j) for j in range(5)) for c in range(6)
    ]
    parent_masks = [0] * ((6**5 + 63) // 64)
    for p in data.parents:
        parent_masks[int(p) // 64] |= 1 << (int(p) % 64)
    forward = [sum(v << (3 * i) for i, v in enumerate(p)) for p in PERMS]
    inverse = [sum(p.index(v) << (3 * v) for v in range(5)) for p in PERMS]
    profile_rows = [r[0] for r in profiles]
    raw = {
        "retainedWords": pack(data.retained, 18),
        "parentWords": parent_masks,
        "profileWords": pack(profile_rows, 18),
        "forwardWords": pack(forward, 15),
        "inverseWords": pack(inverse, 15),
        "columnWords": exponent_codes,
    }
    lines = [
        "module",
        "",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
        "",
        "/-!",
        "# Published M=12 source parents, retained boxes, profiles and permutations",
        "",
        "oq_supports: mub6",
        "-/",
        "",
        "@[expose] public section",
        "namespace QatlibOpenQuestions.MUB6.TaoM12",
        "",
        "def lookup (t : Array (Array Nat)) (i : Nat) : Nat := (t.getD (i/16) #[]).getD (i%16) 0",
        "",
        "def unpack (t : Array (Array Nat)) (w i : Nat) : Nat := (lookup t (i/16) >>> (w*(i%16))) % (2^w)",
        "",
    ]
    for k, vs in raw.items():
        lines += [f"def {k} : Array (Array Nat) :=", table(vs), ""]
    lines += ["end QatlibOpenQuestions.MUB6.TaoM12", ""]
    return "\n".join(lines)


def shard(data, lo, hi, step):
    if not 0 <= lo < hi <= ORDER or step <= 0:
        raise ValueError("invalid original M=12 range")
    name = f"Range{lo}to{hi}"
    lines = [
        "module",
        "",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12Transport",
        "import Lean.Util.CollectAxioms",
        "",
        "/-!",
        f"# Source M=12 boxes [{lo}, {hi})",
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
        "namespace QatlibOpenQuestions.MUB6.TaoM12",
        f"namespace {name}",
        "",
        "open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
        "",
        "def recordWords : Array (Array Nat) :=",
        table(pack(data.records[lo:hi], 23)),
        "",
        f"def record (n : Nat) : Nat := unpack recordWords 23 (n-{lo})",
        "",
        "private def good (n : Nat) : Bool := checkEntry n (record n)",
        "",
    ]
    groups = [(i, min(step, hi - i)) for i in range(lo, hi, step)]
    for start, length in groups:
        lines += [
            f"private theorem ok{start} : checkRange {start} good {length} = true := by decide +kernel",
            "",
        ]

    def join(a, b):
        if b - a == 1:
            return "ok" + str(groups[a][0])
        k = (a + b) // 2
        start = groups[a][0]
        mid = groups[k][0]
        end = groups[b - 1][0] + groups[b - 1][1]
        return f"(checked_append {start} good {mid - start} {end - mid}\n    {join(a, k)} {join(k, b)})"

    lines += [
        f"private theorem allChecked : checkRange {lo} good {hi - lo} = true :=",
        "  " + join(0, len(groups)),
        "",
        f"theorem classified (n : Nat) (hs : {lo} ≤ n) (he : n < {hi}) (hp : survivingParent n = true) :",
        "    (∃ k : Fin 24240, retainedId k = n) ∨",
        "      ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,",
        "        OriginalMatch n c j p neg w := by",
        "  apply classified_of_checked (record := record n) hp",
        f"  exact checked_at {lo} good allChecked n hs he",
        "",
        "run_cmd do",
        "  for ax in ← Lean.collectAxioms ``classified do",
        "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
        '      throwError "unexpected axiom in original M=12 transport: {ax}"',
        "",
        f"end {name}",
        "end QatlibOpenQuestions.MUB6.TaoM12",
        "",
    ]
    return "\n".join(lines)


def all_ranges(data, output):
    """Emit eight actual modules, one full-domain consumer, and their byte-level manifest."""
    output.mkdir(parents=True, exist_ok=True)
    intervals = [(i, i + ORDER // 8) for i in range(0, ORDER, ORDER // 8)]
    files = {}
    names = []
    for i, (lo, hi) in enumerate(intervals):
        filename = f"TaoM12OriginalRange{i}.lean"
        text = shard(data, lo, hi, 256)
        (output / filename).write_text(text)
        files[filename] = hashlib.sha256(text.encode()).hexdigest()
        names.append(f"QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalRange{i}")
    lines = [
        "module",
        "",
        *["public import " + k for k in names],
        "import Lean.Util.CollectAxioms",
        "",
        "/-!",
        "# Complete classification of all original M=12 Tao boxes",
        "",
        "oq_supports: mub6",
        "-/",
        "",
        "public section",
        "",
        "namespace QatlibOpenQuestions.MUB6.TaoM12",
        "",
        "theorem all_originals (n : Fin 248832) (hp : survivingParent n.val = true) :",
        "    (∃ k : Fin 24240, retainedId k = n.val) ∨",
        "      ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,",
        "        OriginalMatch n.val c j p neg w := by",
    ]

    def split(first, after, indent):
        if after == first + 1:
            lo, hi = intervals[first]
            lines.append(
                indent
                + f"exact Range{lo}to{hi}.classified n.val (by omega) (by omega) hp"
            )
            return
        middle = (first + after) // 2
        lines.append(indent + f"by_cases h{middle} : n.val < {intervals[middle][0]}")
        for a, b in ((first, middle), (middle, after)):
            lines.append(indent + "·")
            split(a, b, indent + "  ")

    split(0, len(intervals), "  ")
    lines.extend(
        [
            "",
            "run_cmd do",
            "  for ax in ← Lean.collectAxioms ``all_originals do",
            '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"',
            "",
            "end QatlibOpenQuestions.MUB6.TaoM12",
            "",
        ]
    )
    text = "\n".join(lines)
    path = output / "TaoM12AllOriginals.lean"
    path.write_text(text)
    files[path.name] = hashlib.sha256(text.encode()).hexdigest()
    return {"source_count": ORDER, "ranges": intervals, "files_sha256": files}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path)
    sub = cli.add_subparsers(dest="mode", required=True)
    d = sub.add_parser("data")
    d.add_argument("output", type=Path)
    d = sub.add_parser("shard")
    d.add_argument("lo", type=int)
    d.add_argument("hi", type=int)
    d.add_argument("output", type=Path)
    d.add_argument("--step", type=int, default=256)
    d = sub.add_parser("full")
    d.add_argument("output", type=Path)
    d.add_argument("manifest", type=Path)
    args = cli.parse_args()
    data = read(args.archive)
    if args.mode == "full":
        args.manifest.write_text(
            json.dumps(all_ranges(data, args.output), indent=2) + "\n"
        )
        raise SystemExit
    args.output.write_text(
        base(data, profile_level(DEFAULT_PROFILES)["profiles"])
        if args.mode == "data"
        else shard(data, args.lo, args.hi, args.step)
    )
