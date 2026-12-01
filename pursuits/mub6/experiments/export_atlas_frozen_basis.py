"""Bind the release's exact dyadic normal basis and a small integer invertibility witness."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

SOURCE_SHA = "a201d41d0579d79b6f67077b8b2222878a3f54cc781395feb29b7449e7c29cd3"
MODULE = "QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasFrozenBasisData.lean"


def invert(matrix):
    n = len(matrix)
    rows = [row + [Fraction(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if rows[i][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [value / rows[k][k] for value in rows[k]]
        for i in range(n):
            if i != k and rows[i][k]:
                weight = rows[i][k]
                rows[i] = [a - weight * b for a, b in zip(rows[i], rows[k], strict=True)]
    return [row[n:] for row in rows]


def vector(xs):
    return "![" + ", ".join(map(str, xs)) + "]"


def export(source):
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA:
        raise ValueError("unexpected frozen-basis source")
    raw = json.loads(data)
    seed = [(1, 1), (1, 2), (2, 1), (2, 2)]
    free = [(i, j) for i in range(1, 6) for j in range(1, 6) if (i, j) not in seed]
    if list(map(list, free)) != raw["free_indices"]:
        raise ValueError("unexpected source coordinate order")
    exact = [[Fraction.from_float(float.fromhex(v)) for v in row] for row in raw["T_hex"]]
    scale = max(x.denominator for row in exact for x in row)
    integers = [[int(x * scale) for x in row] for row in exact]
    if any(Fraction(z, scale) != x for row, xr in zip(integers, exact) for z, x in zip(row, xr)):
        raise ValueError("inexact dyadic representation")
    approx = [[round(x * 16) for x in row] for row in invert(exact)]
    product = [[sum(b * x for b, x in zip(row, col)) for col in zip(*integers)] for row in approx]
    margins = [abs(row[i]) - sum(abs(x) for j, x in enumerate(row) if i != j) for i, row in enumerate(product)]
    if min(margins) <= 0:
        raise ValueError("failed strict row diagonal dominance")
    return f"""module

public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Frozen normal-coordinate change of basis used by the whole-ball certificate
oq_supports: mub6

Source file SHA256 `{SOURCE_SHA}`.
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis

abbrev I := Fin 21
abbrev C := Fin 5 × Fin 5

/-- Positions in the 5 by 5 dephased interior, initially numbered 1 through 5 by the source. -/
def seedCell : Fin 4 → C := {vector([f"({i-1},{j-1})" for i,j in seed])}
def freeCell : I → C := {vector([f"({i-1},{j-1})" for i,j in free])}

/-- The exact source dyadic matrix is `numerator / denominator`. -/
def denominator : ℤ := {scale}
def numerator : Matrix I I ℤ := Matrix.of ![
  """ + ",\n  ".join(map(vector, integers)) + """]

/-- Nearest integers to sixteen times each exact inverse entry, ties to even. -/
def preconditioner : Matrix I I ℤ := Matrix.of ![
  """ + ",\n  ".join(map(vector, approx)) + """]

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output", type=Path, default=Path(MODULE))
    args = parser.parse_args()
    args.output.write_text(export(args.source))
