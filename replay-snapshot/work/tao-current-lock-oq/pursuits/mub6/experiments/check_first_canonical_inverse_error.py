"""Validate a dyadic representative of the canonical left inverse on the original first-center matrix box."""

import argparse
from fractions import Fraction as F
import gzip
import hashlib
import itertools
import json
from pathlib import Path

from check_first_hessian_error import center_frames, encode
from check_first_tangent_error import ROOT, mm
from check_seed_atlas_cap_rows import EXPECTED_SHA256
from export_atlas_frozen_basis import SOURCE_SHA


def jacobian_boxes(basis):
    frame, _, _, h = center_frames(basis)
    radius = F(1, 2**18)
    midpoint, radii = [], []
    for component in (0, 1):
        for i, l in itertools.combinations(range(6), 2):
            values, errors = [], []
            for j in range(21):
                value, error = 0, 0
                for k in range(6):
                    a, b = h[i][k]
                    c, d = h[l][k]
                    weight = (a * d - b * c, a * c + b * d)[component]
                    bound = (abs(a) + abs(b) + abs(c) + abs(d)) * radius + 2 * radius**2
                    difference = frame[6 * i + k][j] - frame[6 * l + k][j]
                    value += weight * difference
                    error += bound * abs(difference)
                values.append(value)
                errors.append(error)
            midpoint.append(values)
            radii.append(errors)
    return midpoint, radii


def suggested_inverse(midpoint):
    """Use floating point only to propose integers. The validation has no NumPy dependency."""
    import numpy as np

    x = np.array(midpoint, float)
    approx = np.linalg.solve(x.T @ x, x.T)
    return [[int(round(v * 2**32)) for v in row] for row in approx]


def verify(basis, candidate):
    a, radii = jacobian_boxes(basis)
    w = [[F(z, 2**32) for z in row] for row in candidate]
    if len(w) != 21 or any(len(row) != 30 for row in w):
        raise ValueError("dyadic left inverse has incorrect dimensions")
    original = ROOT / "notes/seed0-wholeball-normal-jacobian.json.gz"
    src = json.loads(gzip.decompress(original.read_bytes()))
    reference = [[F(v, 4096) for v in row] for row in src["reference_scaled_4096"]]
    if not all(
        abs(c - d) <= F(1, 256)
        for row, ref in zip(a, reference, strict=True)
        for c, d in zip(row, ref, strict=True)
    ):
        raise ValueError("the midpoint escapes the source Gram certificate rectangle")
    transpose = list(zip(*a, strict=True))
    comparison = mm(mm(transpose, a), w)
    residual_square = sum(
        (q - v) ** 2
        for row, ref in zip(transpose, comparison, strict=True)
        for q, v in zip(row, ref, strict=True)
    )
    radius_square = sum(v * v for row in radii for v in row)
    residual_bound = F(15, 10**9)
    radius_bound = F(301, 10**6)
    if residual_square > residual_bound**2 or radius_square > radius_bound**2:
        raise ValueError(
            "normal-equation residual or source Jacobian uncertainty too large"
        )
    inverse = F(8, 5)
    error = inverse**2 * (2 * radius_bound + residual_bound)
    cap = F(31, 20000)
    if error > cap:
        raise ValueError("canonical inverse displacement exceeds the requested cap")
    return {
        "seed_index": 0,
        "source_atlas_sha256": EXPECTED_SHA256,
        "frozen_basis_sha256": SOURCE_SHA,
        "source_jacobian_sha256": hashlib.sha256(original.read_bytes()).hexdigest(),
        "dyadic_denominator": 2**32,
        "left_proposal": candidate,
        "jacobian_frobenius_radius_squared": encode(radius_square),
        "normal_equation_residual_squared": encode(residual_square),
        "normal_equation_residual_bound": encode(residual_bound),
        "jacobian_frobenius_radius_bound": encode(radius_bound),
        "inverse_difference_bound": encode(cap),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--candidate",
        type=Path,
        help="use the stored proposal for a standard-library-only replay",
    )
    args = parser.parse_args()
    if args.candidate:
        candidate = json.loads(gzip.decompress(args.candidate.read_bytes()))[
            "left_proposal"
        ]
    else:
        candidate = suggested_inverse(jacobian_boxes(args.basis)[0])
    result = verify(args.basis, candidate)
    args.output.write_bytes(
        gzip.compress(
            json.dumps(result, sort_keys=True, separators=(",", ":")).encode(), mtime=0
        )
    )
