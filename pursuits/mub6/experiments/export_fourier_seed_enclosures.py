"""Generate the four-row Fourier enclosure modules from the fixed source atlas and rational witnesses."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

from check_atlas_tangent_norms import UPSTREAM, read_atlas, scaled_integers
from check_seed_atlas_cap_rows import EXPECTED_SHA256, decode_dyadic


NOTES = Path(__file__).resolve().parents[1] / "notes"
WITNESS_SHA = "75655073e5d32002e04da1d793dccc5d638cb9354411a0aa34762d654feebb01"
PACKAGE = "QatlibOpenQuestions.OpenQuestions.MUB6"
NAMESPACE = "QatlibOpenQuestions.MUB6.FourierSeedReuse"


def vector(entries):
    return "![" + ", ".join(map(str, entries)) + "]"


def grid(entries):
    return [entries[start:start + 6] for start in range(0, 36, 6)]


def matrix(rows):
    return "![" + ",\n    ".join(vector(row) for row in rows) + "]"


def rational(value):
    if value.denominator == 1:
        return str(value.numerator)
    return f"({value.numerator}/{value.denominator})"


def permutation(entries):
    if sorted(entries) != list(range(6)):
        raise ValueError("invalid Fourier permutation")
    inverse = [entries.index(value) for value in range(6)]
    return (f"{{ toFun := {vector(entries)}, invFun := {vector(inverse)}, "
            "left_inv := by decide +kernel, right_inv := by decide +kernel }")


def write_module(output, name, imports, declarations):
    header = [
        "module", "", *["public import " + mod for mod in imports],
        "import Lean.Util.CollectAxioms", "",
        "/-! Certified subset of original seed phase enclosures in the Fourier neighborhood.",
        "oq_supports: mub6", "-/", "@[expose] public section", "set_option autoImplicit false",
        "set_option warningAsError true", "set_option maxRecDepth 32000",
        "set_option maxHeartbeats 0", f"namespace {NAMESPACE}.{name}", "",
    ]
    (output / f"{name}.lean").write_text("\n".join([
        *header, *declarations, "", f"end {NAMESPACE}.{name}", "",
    ]))


def witness_lines(row, seed, bounds):
    index = row["index"]
    den, u, col, lam = scaled_integers(seed, bounds)
    radius, normal = map(decode_dyadic, (seed["r"], seed["n"]))
    budget = Fraction(7, 40) - radius * Fraction(lam, den) - normal
    if budget < 0 or budget != Fraction(row["budget"]) or any(
        Fraction(row[k]) > budget**2 for k in ("center_square_lo", "center_square_hi")
    ):
        raise ValueError(f"endpoint budget mismatch in seed {index}")
    phases = [rational(decode_dyadic(v)) for v in seed["P"]]
    tangent = vector(vector(vector(cell) for cell in block) for block in grid(u))
    return [
        f"/-- Released phase enclosure and Fourier orbit witness for original seed {index}. -/",
        f"def seed{index} : Witness where",
        "  phases := " + matrix(grid(phases)), f"  frame := ⟨{den}, {tangent}, {col}, {lam}⟩",
        "  radius := " + rational(radius), "  normal := " + rational(normal),
        "  rows := " + permutation(row["rows"]), "  cols := " + permutation(row["columns"]),
        "  wind := " + matrix(grid(row["winding"])), "",
        f"/-- The Gram bounds and both rational π endpoint tests hold for seed {index}. -/",
        f"theorem seed{index}_checked : seed{index}.check = true := by decide +kernel", "",
    ]


def write_group(output, index, rows, seeds, bounds):
    name = f"Group{index:02d}"
    declarations = []
    entries = []
    tests = []
    for row in rows:
        i = row["index"]
        declarations.extend(witness_lines(row, seeds[i], bounds[i]))
        entries.append(f"({i},⟨seed{i},seed{i}_checked⟩)")
        tests.append(f"``seed{i}_checked")
    declarations.extend([
        "/-- The four checked enclosures in their original atlas order. -/" if len(rows) == 4
        else "/-- The checked enclosure at the final source index. -/",
        "def records : List (Fin 2775 × {s : Witness // s.check = true}) := [" + ",".join(entries) + "]", "",
        "/-- The real projected center of each of these four enclosures fits its remaining budget. -/"
        if len(rows) == 4 else "/-- The real projected center of the final enclosure fits its budget. -/",
        f"theorem centers (i : Fin {len(rows)}) :", "    let s := (records.get i).2.val",
        "    (∑ p : Index, (centered s.offset p.1 p.2)^2) ≤ (s.budget : ℝ)^2 :=",
        "  center_bound _ (records.get i).2.property", "", "#print axioms centers", "run_cmd do",
        "  for decl in #[" + ", ".join([*tests, "``centers"]) + "] do",
        "    for ax in ← Lean.collectAxioms decl do",
        "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
        '        throwError "{decl} uses {ax}"',
    ])
    write_module(output, name, [PACKAGE + ".FourierSeedReuse"], declarations)


def write_table(output, groups, rows):
    declarations = [
        "/-- The 97 checked phase enclosures, paired with their published seed identifiers. -/",
        "def records : List (Fin 2775 × {s : Witness // s.check = true}) := [" +
        ",".join(g + ".records" for g in groups) + "].flatten", "",
        "/-- The exact original identifiers of the checked charts in increasing order. -/",
        "theorem identifiers : records.map Prod.fst = [" +
        ",".join(str(r["index"]) for r in rows) + "] := by decide +kernel", "",
        "/-- Exactly 97 source enclosures have been materialized. -/",
        "theorem count : records.length = 97 := by decide +kernel", "",
        "/-- Every record has the real projected center bound consumed by the Fourier geometry. -/",
        "theorem centers (i : Fin records.length) :",
        "    let s := (records.get i).2.val",
        "    (∑ p : Index, (centered s.offset p.1 p.2)^2) ≤ (s.budget : ℝ)^2 :=",
        "  center_bound _ (records.get i).2.property", "", "#print axioms centers", "run_cmd do",
        "  for decl in #[``identifiers, ``count, ``centers] do",
        "    for ax in ← Lean.collectAxioms decl do",
        "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
        '        throwError "{decl} uses {ax}"',
    ]
    write_module(output, "Whole", [f"{PACKAGE}.FourierSeedEnclosures.{g}" for g in groups], declarations)


def generate(output, group):
    data = gzip.decompress((NOTES / "fourier-seed-enclosures.json.gz").read_bytes())
    if hashlib.sha256(data).hexdigest() != WITNESS_SHA:
        raise ValueError("unexpected rational witness archive")
    rows = json.loads(data)
    bound_file = json.loads(gzip.decompress((NOTES / "atlas-tangent-norm-bounds.json.gz").read_bytes()))
    seeds = read_atlas()
    indices = [row["index"] for row in rows]
    if (len(rows) != 97 or indices != sorted(set(indices)) or not all(0 <= i < len(seeds) for i in indices)
            or len(seeds) != len(bound_file["bounds"]) or len(seeds) != 2775
            or bound_file["upstream"] != UPSTREAM or bound_file["atlas_sha256"] != EXPECTED_SHA256):
        raise ValueError("unexpected source indices or tangent-bound provenance")
    output.mkdir(parents=True, exist_ok=True)
    groups = []
    for start in range(0, len(rows), 4):
        index = start // 4
        groups.append(f"Group{index:02d}")
        if group is None or group == index:
            write_group(output, index, rows[start:start + 4], seeds, bound_file["bounds"])
    if group is None:
        write_table(output, groups, rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--group", type=int, choices=range(25))
    args = parser.parse_args()
    generate(args.output, args.group)
