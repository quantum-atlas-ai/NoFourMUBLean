"""Recompute the entire first center's cubic predictor proposal, using exact fractions."""
import argparse
from decimal import Decimal, ROUND_HALF_EVEN, localcontext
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


def positive_minors(gram, scale, bound):
    """Compute the integer leading principal minors by symmetric Bareiss elimination."""
    dim = len(gram)
    upper = bound.numerator**2*scale**2
    a = [[upper*int(i == j)-bound.denominator**2*gram[i][j]
          for j in range(dim)] for i in range(dim)]
    previous = 1
    pivots = []
    for k in range(dim):
        pivot = a[k][k]
        if pivot <= 0:
            raise ValueError(f"nonpositive cubic Gram pivot at {k} for bound {bound}")
        pivots.append(pivot)
        for i in range(k+1, dim):
            for j in range(i, dim):
                updated, remainder = divmod(pivot*a[i][j]-a[i][k]*a[k][j], previous)
                if remainder:
                    raise ArithmeticError("cubic Gram elimination lost exact divisibility")
                a[i][j] = a[j][i] = updated
        previous = pivot
    return pivots


def direct_tube(perturbation):
    """Keep the original phase/radius contract and enlarge only its auxiliary normal tube."""
    from check_seed_atlas_cap_rows import ATLAS
    from cover_seed_atlas_spheres import load_cert
    seed = load_cert(ATLAS)["seeds"][0]
    radius = Fraction.from_float(float.fromhex(seed["r"]))
    budget = Fraction.from_float(float.fromhex(seed["n"]))
    u, beta = Fraction(1000251, 10**6), Fraction(1319, 1000)
    x, tau = 1+Fraction(1, 10**10), Fraction(7, 2500)
    t3, t4, l5 = Fraction(16, 5), Fraction(110), Fraction(500)
    if not 3+perturbation < t3:
        raise ValueError("the projected cubic proposal leaves too little room")
    rate = Fraction(28, 5)*x*(u*radius+beta*radius**2/2+x*tau)
    residual = t3*radius**3/6+t4*radius**4/24+l5*radius**5/120
    self_margin = tau-residual-rate*tau
    phase_margin = budget-(beta*radius**2/2+x*tau+Fraction(1, 7500)+radius/Fraction(4000))
    assert 0 <= rate < 1 and self_margin > Fraction(5, 100000)
    assert phase_margin > Fraction(9, 100000)
    return {k: str(v) for k, v in (("source_radius", radius), ("source_phase_budget", budget),
        ("tau", tau), ("t3", t3), ("t4", t4), ("l5", l5), ("rate", rate),
        ("residual", residual), ("self_mapping_margin", self_margin), ("phase_margin", phase_margin))}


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
    gram = [[sum(a*b for a, b in zip(row, other, strict=True)) for other in numerators]
            for row in numerators]
    pivots = positive_minors(gram, scale, Fraction(3))
    encoded = b"".join(p.to_bytes((p.bit_length()+7)//8, "big")+b"\n" for p in pivots)
    record["exact_spectral_check"] = {
        "method": "positive leading principal minors of 9 scale² I - numerator numeratorᵀ",
        "positive_leading_minors": len(pivots), "principal_minor_bit_lengths": [p.bit_length() for p in pivots],
        "principal_minor_sha256": hashlib.sha256(encoded).hexdigest(), "operator_strict_upper": "3"}
    record["direct_normal_tube"] = direct_tube(perturbation)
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


def spectral_source(record, numerators):
    """Produce an integer factor and verify its entire posterior Gram residual exactly."""
    size = len(numerators)
    scale = int(record["integer_scale"])
    center, rem = divmod(191*scale, 64)
    if rem:
        raise ValueError("the dyadic spectral-center denominator does not divide the scale")
    gram = [[sum(a*b for a, b in zip(x, y, strict=True)) for y in numerators] for x in numerators]
    with localcontext() as ctx:
        ctx.prec = len(str(scale))+40
        lower = [[Decimal(0)]*size for _ in range(size)]
        for i in range(size):
            for j in range(i+1):
                entry = Decimal((center**2 if i == j else 0)-gram[i][j]) - sum(
                    lower[i][k]*lower[j][k] for k in range(j))
                lower[i][j] = entry.sqrt() if i == j else entry/lower[j][j]
        factor = [[int(x.to_integral_value(rounding=ROUND_HALF_EVEN)) for x in row] for row in lower]
    for i in range(size):
        for j in range(size):
            residual = gram[i][j]+sum(a*b for a, b in zip(factor[i],factor[j], strict=True))
            assert abs(residual-(center**2 if i == j else 0)) <= 100*scale
    return ("""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicData
import Lean.Util.CollectAxioms

/-!
# Integer Gram certificate for the complete first cubic proposal in its 21 output coordinates
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData

""" + f"def spectralCenter : ℤ := {center}\n"+
        lean_matrix("factor", "(Fin 21) (Fin 21)", factor) + """
def gramDefect (i j : Fin 21) : ℤ :=
  (∑ k, numerator i k*numerator j k) + (∑ k, factor i k*factor j k) -
    (if i=j then spectralCenter^2 else 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem spectral_defect : ∀ i j : Fin 21, |gramDefect i j| ≤ 100*scale := by decide +kernel

#print axioms spectral_defect
run_cmd do
  for ax in ← Lean.collectAxioms ``spectral_defect do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
""")


def row_checks(name, count, equation):
    """Let Lean release the finite evaluator state between distinct original output rows."""
    leaves = [f"private theorem {name}_{i:02} : ∀ j : Fin 64, {equation.format(i=i)} := by decide +kernel"
              for i in range(count)]
    statement = f"theorem {name} : ∀ i : Fin {count}, ∀ j : Fin 64, {equation.format(i='i')} := by"
    steps = [f"  · exact {name}_{i:02}" for i in range(count)]
    return "\n\n".join(leaves)+"\n\n"+statement+"\n  intro i\n  fin_cases i\n"+"\n".join(steps)+"\n\n"


def source_binding(basis, record, numerators):
    """Tie all 64 ordered cubic columns to the frozen complex weights and source frames."""
    _, u, h, center = center_frames(basis)
    t = 36*2**90
    raw_scale = 2**62*t**3
    raw = cubic_rows(u, h, center)
    raw_num = [[int(x*raw_scale) for x in row] for row in raw]
    if any(Fraction(n, raw_scale) != x for rr, xx in zip(raw_num, raw, strict=True)
           for n, x in zip(rr, xx, strict=True)):
        raise ArithmeticError("unexpected off-grid raw third tensor")
    factor, remainder = divmod(raw_scale*2**32, int(record["integer_scale"]))
    assert remainder == 0 and factor == 216
    w = json.loads(gzip.decompress((ROOT / "notes/seed0-canonical-left-proposal.json.gz").read_bytes()))
    for i, wr in enumerate(w["left_proposal"]):
        for j, col in enumerate(zip(*raw_num, strict=True)):
            assert sum(a*b for a, b in zip(wr, col, strict=True)) == factor*numerators[i][j]
    return ("""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicData
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualData
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-!
# The published midpoint weights, both dyadic frames and the inverse give every cubic coefficient
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
open StoredJacobian
open ForcedCompletion.Seed0 (centerRe centerIm)
open QuadraticProposal (uDiff hDiff)
open FirstTangent (uDen)

""" + lean_matrix("rawNumerator", "(Fin 30) (Fin 64)", raw_num)+"""
def firstIndex (j : Fin 64) : Fin 4 := ⟨j.val/16, by omega⟩
def middleIndex (j : Fin 64) : Fin 4 := ⟨j.val/4%4, Nat.mod_lt _ (by decide)⟩
def lastIndex (j : Fin 64) : Fin 4 := ⟨j.val%4, Nat.mod_lt _ (by decide)⟩
def pairIndex (a b : Fin 4) : Fin 16 := ⟨4*a.val+b.val, by omega⟩

def sourceTerm (i : Fin 30) (k : Fin 6) (j : Fin 64) : ℤ :=
  let a := firstIndex j
  let b := middleIndex j
  let c := lastIndex j
  let row := rows (rowIndex i)
  let zr := centerRe row.1 k*centerRe row.2 k + centerIm row.1 k*centerIm row.2 k
  let zi := centerIm row.1 k*centerRe row.2 k - centerRe row.1 k*centerIm row.2 k
  let rt := -(hDiff i k (pairIndex a b)*uDiff i k c + hDiff i k (pairIndex b c)*uDiff i k a +
    hDiff i k (pairIndex a c)*uDiff i k b)*uDen
  let it := -(uDiff i k a*uDiff i k b*uDiff i k c)
  if isImag i then zi*rt+zr*it else zr*rt-zi*it

set_option maxRecDepth 20000
set_option maxHeartbeats 48000000

""" + row_checks("source_raw_coefficients", 30, "rawNumerator {i} j = ∑ k, sourceTerm {i} k j") +
        row_checks("projected_coefficients", 21, "216*numerator {i} j = ∑ k, InverseProposal.wNum {i} k*rawNumerator k j") + """
theorem combined_scale : 2^62*uDen^3*InverseProposal.wScale=216*scale := by decide +kernel

#print axioms projected_coefficients
run_cmd do
  for n in [``source_raw_coefficients,``projected_coefficients,``combined_scale] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path, help="original cert/wholeball_basis.json")
    parser.add_argument("record", type=Path)
    parser.add_argument("--lean-output", type=Path)
    parser.add_argument("--spectral-output", type=Path)
    parser.add_argument("--binding-output", type=Path)
    args = parser.parse_args()
    report, numbers = build(args.basis)
    args.record.write_text(json.dumps(report, indent=2)+"\n")
    if args.lean_output:
        args.lean_output.write_text(lean_source(report, numbers))
    if args.spectral_output:
        args.spectral_output.write_text(spectral_source(report, numbers))
    if args.binding_output:
        args.binding_output.write_text(source_binding(args.basis, report, numbers))
