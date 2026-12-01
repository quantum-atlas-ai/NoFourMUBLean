"""Recompute the entire first center's cubic predictor proposal, using exact fractions."""
import argparse
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path

from check_first_hessian_error import center_frames
from check_first_tangent_error import ROOT
from check_seed_atlas_cap_rows import EXPECTED_SHA256
from export_atlas_frozen_basis import SOURCE_SHA
from export_first_inverse_proposal import lean_matrix


def cubic_rows(tangent, hessian, center):
    triples = list(itertools.product(range(4), repeat=3))
    real, imag = [], []
    for i, l in itertools.combinations(range(6), 2):
        rr, ii = [0] * len(triples), [0] * len(triples)
        for k in range(6):
            a, b = center[i][k]
            c, d = center[l][k]
            zr, zi = a*c+b*d, b*c-a*d
            u = [x-y for x, y in zip(tangent[6*i+k], tangent[6*l+k], strict=True)]
            h = [x-y for x, y in zip(hessian[6*i+k], hessian[6*l+k], strict=True)]
            for j, (s, t, v) in enumerate(triples):
                re = -(h[4*s+t]*u[v] + h[4*t+v]*u[s] + h[4*s+v]*u[t])
                im = -u[s]*u[t]*u[v]
                rr[j] += zr*re - zi*im
                ii[j] += zi*re + zr*im
        real.append(rr)
        imag.append(ii)
    return real + imag


def build(basis):
    _, tangent, hessian, center = center_frames(basis)
    inverse = ROOT / "notes/seed0-canonical-left-proposal.json.gz"
    source = json.loads(gzip.decompress(inverse.read_bytes()))
    if (source["source_atlas_sha256"], source["frozen_basis_sha256"], source["seed_index"],
        source["dyadic_denominator"]) != (EXPECTED_SHA256, SOURCE_SHA, 0, 2**32):
        raise ValueError("the canonical left inverse is not from the first published source frame")
    cols = list(zip(*cubic_rows(tangent, hessian, center), strict=True))
    matrix = [[sum(a*b for a, b in zip(w, col, strict=True))/source["dyadic_denominator"]
               for col in cols] for w in source["left_proposal"]]
    assert len(matrix) == 21 and len(cols) == 64
    scale = math.lcm(*(x.denominator for row in matrix for x in row))
    numerators = [[int(scale*x) for x in row] for row in matrix]
    mass = sum(x*x for row in numerators for x in row)
    assert 25*mass < 441*scale**2
    a, b = Fraction(1001, 1000), Fraction(1319, 1000)
    da, db, eta = Fraction(1, 4000), Fraction(6, 1000), Fraction(1, 40000)
    raw_cap = 3*Fraction(7, 2)*a*b + 5*a**3
    movement = 3*Fraction(7, 2)*(da*b+a*db) + 15*da*a**2
    perturbation = Fraction(8, 5)*(movement+eta*raw_cap) + Fraction(31, 20000)*(1+eta)*raw_cap
    assert Fraction(21, 5)+perturbation < Fraction(9, 2)
    inputs = [inverse, ROOT / "notes/seed0-forced-completion-points.json",
              ROOT / "notes/seed0-normal-tangent-proposals.json.gz"]
    data = json.dumps(numerators, separators=(",", ":")).encode()
    record = {"source_seed": 0, "atlas_sha256": source["source_atlas_sha256"],
              "frozen_basis_sha256": hashlib.sha256(basis.read_bytes()).hexdigest(),
              "inputs": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
              "coordinates": "real row pairs, then imaginary row pairs; ordered tensor columns 16i+4j+k",
              "shape": [21, 64], "entries": len(matrix)*len(cols),
              "integer_array_sha256": hashlib.sha256(data).hexdigest(), "integer_scale": str(scale),
              "frobenius_squared_numerator": str(mass), "frobenius_strict_upper": "21/5",
              "perturbation_upper_from_stated_direction_and_weight_bounds": str(perturbation),
              "resulting_upper": str(Fraction(21, 5)+perturbation), "calibrated_t3": "9/2"}
    return record, numerators


def lean_source(record, numerators):
    return """module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Util.CollectAxioms

/-!
# Exact first-center proposal for all 21 by 64 ordered cubic Gram coefficients
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
""" + (f"\ndef scale : ℤ := {record['integer_scale']}\n" +
        lean_matrix("numerator", "(Fin 21) (Fin 64)", numerators) + """
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem source_mass :
    25*(∑ i : Fin 21, ∑ j : Fin 64, (numerator i j)^2) < 441*scale^2 := by decide +kernel

#print axioms source_mass
run_cmd do
  for a in ← Lean.collectAxioms ``source_mass do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path, help="original cert/wholeball_basis.json")
    parser.add_argument("record", type=Path)
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    report, numbers = build(args.basis)
    args.record.write_text(json.dumps(report, indent=2)+"\n")
    if args.lean_output:
        args.lean_output.write_text(lean_source(report, numbers))
