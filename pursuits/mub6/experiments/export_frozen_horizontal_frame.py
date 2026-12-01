"""Bind X = horizontal_basis(FREE) * T to exact integer columns for its global norm check."""

import argparse
from fractions import Fraction as F
import hashlib
import itertools
import json
from pathlib import Path
from check_first_tangent_error import frame_entry, mm
from export_atlas_frozen_basis import SOURCE_SHA, vector


def export(path):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA:
        raise ValueError("unexpected frozen basis")
    obj = json.loads(data)
    free = list(map(tuple, obj["free_indices"]))
    T = [[F.from_float(float.fromhex(v)) for v in row] for row in obj["T_hex"]]
    D = max(v.denominator for row in T for v in row)
    grid = list(itertools.product(range(6), repeat=2))
    X = mm([[frame_entry(a, c) for a in free] for c in grid], T)
    Xnum = [[int(v * 36 * D) for v in row] for row in X]
    if any(F(v, 36 * D) != a for r, s in zip(Xnum, X) for v, a in zip(r, s)):
        raise ValueError("inexact frozen columns")
    lines = [vector([vector(r) for r in Xnum[6 * i : 6 * i + 6]]) for i in range(6)]
    return (
        """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenBasisData

/-!
# Unfolded rational columns of the release's complete frozen normal matrix
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis

abbrev Cell := Fin 6 × Fin 6

def xscale : ℤ := 36*denominator
def expanded : Fin 6 → Fin 6 → I → ℤ := ![
  """
        + ",\n  ".join(lines)
        + """]
def xnum (p : Cell) (k : I) := expanded p.1 p.2 k

def coordInt (a : C) (p : Cell) : ℤ :=
  (if p.1=a.1.succ ∧ p.2=a.2.succ then 36 else 0) - (if p.1=a.1.succ then 6 else 0)
    - (if p.2=a.2.succ then 6 else 0) + 1

def gnum (i j : I) := ∑ p : Cell, xnum p i*xnum p j

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem bindingX : ∀ (p : Cell) j, xnum p j = ∑ k, coordInt (freeCell k) p*numerator k j :=
  by decide +kernel

theorem gram_entry_close : ∀ i j, |gnum i j-(if i=j then xscale^2 else 0)| * 10^12 ≤ xscale^2 :=
  by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis
"""
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("basis", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    a.output.write_text(export(a.basis))
