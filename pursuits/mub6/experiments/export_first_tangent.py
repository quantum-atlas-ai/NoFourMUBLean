"""Bind the original first tangent frame, its 21-coordinate proposal, and the true-J residual table."""

import argparse
from fractions import Fraction as F
import gzip
import hashlib
import itertools
import json
from pathlib import Path
from capture_atlas_center_sides import COMMIT
from check_first_tangent_error import ROOT, flatten_binary, frame_entry, mm
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert
from export_atlas_frozen_basis import SOURCE_SHA, vector


def export(basis):
    if hashlib.sha256(basis.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError("wrong frozen basis")
    b = json.loads(basis.read_bytes())
    T = [[F.from_float(float.fromhex(x)) for x in row] for row in b["T_hex"]]
    cells = list(itertools.product(range(6), repeat=2))
    free = list(map(tuple, b["free_indices"]))
    seed = list(itertools.product((1, 2), repeat=2))
    V = [[frame_entry(a, c) for a in seed] for c in cells]
    X = mm([[frame_entry(a, c) for a in free] for c in cells], T)
    raw = load_cert(ATLAS)["seeds"][0]
    d = json.load(gzip.open(ROOT / "notes/seed0-normal-tangent-proposals.json.gz"))
    if (d["seed_index"], d["upstream_commit"], d["source_atlas_sha256"]) != (
        0,
        COMMIT,
        EXPECTED_SHA256,
    ):
        raise ValueError("unexpected tangent proposal")
    Z = [[F(x, d["denominator"]) for x in row] for row in d["normal_tangent"]]
    M = flatten_binary(raw, "Mth", 4)
    U = flatten_binary(raw, "U", 4)
    VM = mm(V, M)
    XZ = mm(X, Z)
    u0 = [[a + b for a, b in zip(r, s)] for r, s in zip(VM, XZ)]
    denom = 36 * max(x.denominator for r in T for x in r) * d["denominator"]

    def triple(array):
        return (
            "![\n  "
            + ",\n  ".join(
                vector([vector(row) for row in array[6 * i : 6 * i + 6]])
                for i in range(6)
            )
            + "]\n"
        )

    def rat(z):
        return f"({z.numerator}/{z.denominator})"

    zi = [[int(v * d["denominator"]) for v in row] for row in Z]
    ui = [[int(v * denom) for v in row] for row in u0]
    if any(F(v, denom) != a for r, s in zip(ui, u0) for v, a in zip(r, s)):
        raise ValueError("invalid shared tangent denominator")
    return (
        """module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedZeroFrame
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasExactCenterGram

/-!
# Actual normal-coordinate tangent and the first tangent residual over its entire center matrix box
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent

open NormalBasis NormalGram StoredJacobian ExactCenterGram Neighborhood.Seed0

abbrev Param := Fin 4

def zRaw : Matrix NormalBasis.I Param ℤ := Matrix.of ![
  """
        + ",\n  ".join(map(vector, zi))
        + """]
def z0 (i : NormalBasis.I) (j : Param) : ℚ := (zRaw i j:ℚ)/2^32
def uRaw : Fin 6 → Fin 6 → Param → ℤ := """
        + triple(ui)
        + """
def storedRaw : Fin 6 → Fin 6 → Param → ℚ := """
        + triple([[rat(v) for v in row] for row in U])
        + f"""
def uDen : ℤ := {denom}
"""
        + """
def u0 (p : Cell) (j : Param) : ℚ := (uRaw p.1 p.2 j:ℚ)/(uDen:ℚ)
def storedU (p : Cell) (j : Param) : ℚ := storedRaw p.1 p.2 j
def vcoeff (p : Cell) (j : Param) : ℚ := (coordInt (seedCell j) p:ℚ)/36
def xcoeff (p : Cell) (j : NormalBasis.I) : ℚ := (xnum p j:ℚ)/(xscale:ℚ)

def changeU (i : K) (k : Fin 6) (j : Param) : ℚ :=
  u0 ((rows (rowIndex i)).1,k) j-u0 ((rows (rowIndex i)).2,k) j

def residualMid (i : K) (j : Param) : ℚ := ∑ k, (rawBox i k).m*changeU i k j
def residualRad (i : K) (j : Param) : ℚ := ∑ k, (rawBox i k).r*|changeU i k j|
def residualAbs (i : K) (j : Param) : ℚ := |residualMid i j|+residualRad i j

set_option maxRecDepth 100000
set_option maxHeartbeats 7000000

theorem source_tangent_binding : ∀ p j,
    u0 p j=(∑ k, vcoeff p k*originalFrame k j)+(∑ k, xcoeff p k*z0 k j) := by decide +kernel

theorem source_tangent_gap : (∑ j : Param, ∑ i : Cell, (u0 i j-storedU i j)^2) ≤ (1/2^28:ℚ)^2 := by decide +kernel

theorem source_residual_bound : (∑ j : Param, ∑ i : K, (residualAbs i j)^2) ≤ (69/500000:ℚ)^2 :=
  by decide +kernel

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
"""
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("basis", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    a.output.write_text(export(a.basis))
