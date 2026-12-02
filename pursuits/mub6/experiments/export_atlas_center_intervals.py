"""Render both captured center-side witnesses as exact integer certificates."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
INPUT = ROOT / "pursuits/mub6/notes/no-four-mubs-seed0-center-sides.json.gz"
OUTPUT = ROOT / "QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterPilot.lean"
INPUT_SHA = "70852dc229d981730fcd78f001815204bf447bb80171ac0aa6dedbc3594ed2f2"


def dyadic(pair):
    mantissa, exponent = pair
    return mantissa * Fraction(2) ** exponent


def vector(entries):
    return "![" + ", ".join(entries) + "]"


def matrix(rows):
    return "Matrix.of ![" + ",\n    ".join(vector(row) for row in rows) + "]"


def scaled(x, denominator):
    z = x * denominator
    assert z.denominator == 1
    return str(z.numerator)


def interval(pair, denominator):
    return "⟨" + ", ".join(scaled(x, denominator) for x in pair) + "⟩"


def point(name, pairs, comment):
    entries = [dyadic(pair) for pair in pairs]
    return (
        f"/-- {comment} -/\n"
        f"def {name} : Fin {len(entries)} → ℚ := "
        + vector(f"({x.numerator} / {x.denominator})" for x in entries)
        + "\n\n"
    )


def render_side(side, seed_label="zero"):
    name = side["side"]
    y = [[dyadic(pair) for pair in row] for row in side["Y"]]
    f = [[dyadic(pair) for pair in row[0]] for row in side["F_center"]]
    j = [[[dyadic(pair) for pair in entry] for entry in row] for row in side["J_tube"]]
    dy = max(x.denominator for row in y for x in row)
    df = max(x.denominator for pair in f for x in pair)
    dj = max(x.denominator for row in j for pair in row for x in pair)
    eps, b, q = (dyadic(side[key]) for key in ("epsilon", "b_bound", "q_bound"))
    assert eps.numerator == 1
    return (
        point(name + "Theta", side["theta"], f"Four seed phases used in the {name} center equation.")
        + point(name + "Center", side["p"], f"Refined six-phase {name} center.")
        + f"/-- Seed {seed_label}, {name} center side, from the pinned whole-ball replay. -/\n"
        + f"def {name} : Side where\n"
        + "  y := " + matrix([[scaled(x, dy) for x in row] for row in y]) + "\n"
        + "  f := " + vector(interval(pair, df) for pair in f) + "\n"
        + "  j := " + matrix([[interval(pair, dj) for pair in row] for row in j]) + "\n"
        + f"  dy := {dy}\n  df := {df}\n  dj := {dj}\n"
        + f"  bNum := {b.numerator}\n  bDen := {b.denominator}\n"
        + f"  qNum := {q.numerator}\n  qDen := {q.denominator}\n"
        + f"  epsDen := {eps.denominator}\n\n"
        + f"/-- Kernel computation of all six displacement and six Jacobian row inequalities. -/\n"
        + f"theorem {name}_checks : {name}.check = true := by decide +kernel\n\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    raw = INPUT.read_bytes()
    if hashlib.sha256(raw).hexdigest() != INPUT_SHA:
        raise ValueError("seed-zero witness bundle digest differs")
    data = json.loads(gzip.decompress(raw))
    assert [side["side"] for side in data["sides"]] == ["horizontal", "vertical"]
    header = """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterIntervals

/-!
# Seed zero center-side interval certificates
oq_supports: mub6

Exact data from the pinned binary atlas and Arb replay. Regenerate with
`pursuits/mub6/experiments/export_atlas_center_intervals.py`.
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0

open QatlibOpenQuestions.MUB6.SeedAtlas.Center
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

"""
    text = header + "".join(render_side(side) for side in data["sides"])
    args.output.write_text(text + "end QatlibOpenQuestions.MUB6.SeedAtlas.Center.Seed0\n")


if __name__ == "__main__":
    main()
