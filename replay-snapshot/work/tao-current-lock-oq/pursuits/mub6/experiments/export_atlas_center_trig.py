"""Export checked fixed-point sine and cosine traces for both original seed-zero systems."""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

from export_atlas_center_intervals import INPUT, INPUT_SHA, ROOT, dyadic, vector

OUTPUT = ROOT / "QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasCenterAngles.lean"
D = 2**550
DEPTH = 128
WINDOW = 8


def rounded(q):
    return (q + Fraction(1, 2)) // 1


def trace(x):
    t = x / 2**DEPTH
    a = (rounded(D * (1 - t*t/2)), rounded(D * (t - t**3/6)))
    c, s = a
    points = []
    for i in range(DEPTH):
        if abs(c)>D or abs(s)>D:
            raise ValueError("fixed-point iterate outside component interval")
        nc, ns = c*c - s*s, 2*s*c
        c, s = (nc + D//2)//D, (ns + D//2)//D
        if abs(nc-D*c)>6*D or abs(ns-D*s)>6*D:
            raise ValueError("double-angle rounding predicate failed")
        if (i+1) % WINDOW == 0:
            points.append((c, s))
    return a, points


def pair(a):
    return f"⟨{a[0]}, {a[1]}⟩"


def table(rows):
    return vector(vector(f"angle{j:02d}" for j in rows[3*i:3*i+3]) for i in range(3))


def render(data, namespace="Seed0", pilot=False):
    unique = []
    coeffs = {}
    for side in data["sides"]:
        name = side["side"]
        for kind, coordinates in (("side", "p"), ("seed", "theta")):
            values = [dyadic(p) for p in side[coordinates]]
            ids = []
            for row in data[kind + "_exponents"]:
                x = sum((a*t for a,t in zip(row, values)), Fraction())
                if x not in unique:
                    unique.append(x)
                ids.append(unique.index(x))
            coeffs[name + kind.title()] = ids
    out = ["""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrigTrace
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Certified trigonometric values of the actual seed-zero angles
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Seed0

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
"""]
    for i, x in enumerate(unique[:1] if pilot else unique):
        a, points = trace(x)
        records = ",\n      ".join(pair(p) for p in points)
        out.extend((
            f"def data{i:02d} : Witness where\n"
            f"  angle := ({x.numerator} / {x.denominator})\n"
            f"  first := {pair(a)}\n  checkpoints := [\n      {records}]\n"
            f"  endpoint := {pair(points[-1])}\n",
            f"/-- Certified sine and cosine for source argument {i}. -/\n"
            f"def angle{i:02d} : Checked := ⟨data{i:02d}, by decide +kernel⟩\n",
        ))
    if not pilot:
        for name, ids in coeffs.items():
            out.append(f"def {name} : Fin 3 → Fin 3 → Checked := {table(ids)}\n")
    out.append("end QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Seed0\n")
    return "\n".join(out).replace("Trig.Seed0", "Trig." + namespace)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--pilot", action="store_true", help="render just the first genuine angle")
    args = parser.parse_args()
    raw = INPUT.read_bytes()
    if hashlib.sha256(raw).hexdigest() != INPUT_SHA:
        raise ValueError("seed-zero witness bundle digest differs")
    data = json.loads(gzip.decompress(raw))
    args.output.write_text(render(data,pilot=args.pilot))


if __name__ == "__main__":
    main()
