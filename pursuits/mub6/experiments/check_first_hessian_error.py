"""Check the first seed's quadratic normal-frame residual in exact rational arithmetic."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
from pathlib import Path

from capture_atlas_center_sides import COMMIT
from check_first_tangent_error import ROOT, flatten_binary, frame_entry, mm
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert
from export_atlas_frozen_basis import SOURCE_SHA


def gram_upper_pivots(matrix, bound):
    """Exact Schur pivots of bound² I - matrixᵀ matrix."""
    gram = mm(list(zip(*matrix, strict=True)), matrix)
    n = len(gram)
    remainder = [
        [(bound**2 if i == j else 0) - gram[i][j] for j in range(n)] for i in range(n)
    ]
    pivots = []
    for k in range(n):
        pivot = remainder[k][k]
        if pivot <= 0:
            raise ValueError(f"quadratic-form bound fails at pivot {k}")
        pivots.append(pivot)
        for i in range(k + 1, n):
            multiplier = remainder[i][k] / pivot
            for j in range(i, n):
                remainder[i][j] -= multiplier * remainder[k][j]
                remainder[j][i] = remainder[i][j]
    return pivots


def encode(value):
    return [value.numerator, value.denominator]


def center_frames(basis_path):
    raw = basis_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError("unexpected raw frozen normal basis")
    basis = json.loads(raw)
    center = json.loads(
        (ROOT / "notes/seed0-forced-completion-points.json").read_bytes()
    )
    proposals = json.loads(
        gzip.decompress(
            (ROOT / "notes/seed0-normal-tangent-proposals.json.gz").read_bytes()
        )
    )
    for source in (center, proposals):
        if (
            source["upstream_commit"],
            source["source_atlas_sha256"],
            source["seed_index"],
        ) != (COMMIT, EXPECTED_SHA256, 0):
            raise ValueError("unexpected matrix or tangent source")
    seed = load_cert(ATLAS)["seeds"][0]
    cells = list(itertools.product(range(6), repeat=2))
    seed_cells = list(itertools.product((1, 2), repeat=2))
    free = list(map(tuple, basis["free_indices"]))
    transform = [
        [Fraction.from_float(float.fromhex(v)) for v in row] for row in basis["T_hex"]
    ]
    x = mm([[frame_entry(a, p) for a in free] for p in cells], transform)
    v = [[frame_entry(a, p) for a in seed_cells] for p in cells]

    def proposed(name):
        return [
            [Fraction(value, proposals["denominator"]) for value in row]
            for row in proposals[name]
        ]

    u0 = [
        [a + b for a, b in zip(r, s, strict=True)]
        for r, s in zip(
            mm(v, flatten_binary(seed, "Mth", 4)),
            mm(x, proposed("normal_tangent")),
            strict=True,
        )
    ]
    h0 = mm(x, proposed("normal_hessian"))
    h = [
        [tuple(Fraction(z, center["scale"]) for z in y) for y in row]
        for row in center["completion"]
    ]
    return x, u0, h0, h


def score(basis_path):
    _, u0, h0, h = center_frames(basis_path)
    radius = Fraction(1, 2**18)
    total = Fraction(0)
    for i, l in itertools.combinations(range(6), 2):
        for a, b in itertools.product(range(4), repeat=2):
            real, imag, error = 0, 0, 0
            for k in range(6):
                re, im = h[i][k]
                s, t = h[l][k]
                phase_error = (
                    abs(re) + abs(im) + abs(s) + abs(t)
                ) * radius + 2 * radius**2
                phase_real, phase_imag = re * s + im * t, im * s - re * t
                tensor = (u0[6 * i + k][a] - u0[6 * l + k][a]) * (
                    u0[6 * i + k][b] - u0[6 * l + k][b]
                )
                normal = h0[6 * i + k][4 * a + b] - h0[6 * l + k][4 * a + b]
                real += -tensor * phase_real - normal * phase_imag
                imag += -tensor * phase_imag + normal * phase_real
                error += phase_error * (abs(tensor) + abs(normal))
            total += (abs(real) + error) ** 2 + (abs(imag) + error) ** 2
    tangent_upper = Fraction(1000001, 1000000)
    hessian_upper = Fraction(1313, 1000)
    tangent_pivots = gram_upper_pivots(u0, tangent_upper)
    hessian_pivots = gram_upper_pivots(h0, hessian_upper)
    tangent_frob = Fraction(2)
    if sum(y * y for row in u0 for y in row) > tangent_frob**2:
        raise ValueError("tangent Frobenius bound fails")
    residual = Fraction(201, 10**6)
    if total > residual**2:
        raise ValueError("quadratic residual on the source center box is too large")
    delta = Fraction(1, 4000)
    frame = 1 + Fraction(1, 10**10)
    inverse = Fraction(8, 5)
    bilinear = Fraction(7, 2)
    error = frame * inverse * (residual + bilinear * delta * (2 * tangent_frob + delta))
    beta = Fraction(1319, 1000)
    if error + hessian_upper > beta:
        raise ValueError("the resulting quadratic-frame upper bound exceeds beta")
    return {
        "upstream_commit": COMMIT,
        "source_atlas_sha256": EXPECTED_SHA256,
        "basis_sha256": SOURCE_SHA,
        "seed_index": 0,
        "quadratic_residual_squared_upper": encode(total),
        "quadratic_residual_bound": encode(residual),
        "tangent_operator_proposal_bound": encode(tangent_upper),
        "tangent_frobenius_proposal_bound": encode(tangent_frob),
        "hessian_operator_proposal_bound": encode(hessian_upper),
        "tangent_schur_pivots": list(map(encode, tangent_pivots)),
        "hessian_schur_pivots": list(map(encode, hessian_pivots)),
        "hessian_error_under_tangent_and_derivative_bounds": encode(error),
        "conditional_beta": encode(beta),
        "tangent_error_hypothesis": encode(delta),
        "second_derivative_hypothesis": encode(bilinear),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(
        json.dumps(score(args.basis), indent=2, sort_keys=True) + "\n"
    )
