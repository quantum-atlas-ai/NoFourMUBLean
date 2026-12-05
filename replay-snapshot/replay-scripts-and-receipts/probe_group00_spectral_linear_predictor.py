"""Exact box bounds for a Group00 predictor with a zero quadratic correction."""

from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
import re
import sys

import check_fourier_group00_tangent as released
from verify_scaled_group00_tangent_arithmetic import integer_frame, integer_weight, PAIRS


def bound_weighted_bilinear(frame1, frame2, weight, width, inverse):
    """Squared norm numerator of the projected Hessian in the tensor basis."""
    centers, squared_error = [], 0
    for x in frame1:
        for y in frame2:
            terms = [
                [(x[i][k] - x[j][k]) * (y[i][k] - y[j][k]) for k in range(6)] for i, j in PAIRS
            ]
            mids, radii = [], []
            for p in range(30):
                dx = terms[p % 15]
                adj = 15 + p if p < 15 else p - 15
                mids.append(-sum(w * d for w, d in zip(weight[adj], dx)) if p < 15
                            else sum(w * d for w, d in zip(weight[adj], dx)))
                radii.append(sum(w * abs(d) for w, d in zip(width[adj], dx)))
            column = []
            for row in inverse:
                mu = sum(b * m for b, m in zip(row, mids))
                radius = sum(abs(b) * r for b, r in zip(row, radii))
                column.append(mu)
                squared_error += radius**2
            centers.append(column)
    return list(zip(*centers)), squared_error


def positive_definite(a):
    previous = 1
    while a:
        pivot = a[0][0]
        if pivot <= 0:
            return False
        a = [[exact_divide(pivot * a[i][j] - a[i][0] * a[0][j], previous)
              for j in range(1, len(a))] for i in range(1, len(a))]
        previous = pivot
    return True


def exact_divide(value, divisor):
    q, r = divmod(value, divisor)
    assert r == 0
    return q


def spectral_upper(rows, den, scale=1024):
    gram = [[sum(x*y for x, y in zip(row, col)) * scale**2 for col in rows] for row in rows]
    bound = max(sum(map(abs, row)) for row in gram)
    lo, hi = 0, isqrt(bound) // den + 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        fixed = (mid * den)**2
        d = [[(fixed if i == j else 0) - value for j, value in enumerate(row)]
             for i, row in enumerate(gram)]
        if positive_definite(d):
            hi = mid
        else:
            lo = mid
    return Q(hi, scale)


def up_sqrt(fraction, scale):
    ceiling = isqrt(fraction.numerator * scale**2 // fraction.denominator) + 1
    return Q(ceiling, scale)


def main():
    receipt = json.loads(released.RECEIPT.read_bytes())
    atlas = released.read_atlas()
    frame_path = released.MUB6 / "SeedAtlasFrozenFrameData.lean"
    basis_path = released.MUB6 / "SeedAtlasFrozenBasisData.lean"
    xden = 36 * int(re.search(r"^def denominator : ℤ := (\d+)$", basis_path.read_text(), re.M)[1])
    norm_frame = [[[int(xden * x) for x in row] for row in col]
                  for col in released.read_normal_columns(frame_path, basis_path)]
    box_path = released.JOINT / "Mixed/WholeBallBudgets"
    numbers = {}
    for key, record in receipt["seeds"].items():
        index = int(key)
        u_den, u_frame, _ = integer_frame(index, atlas)
        w, e = integer_weight(index)
        inverse = record["left_inverse_numerators"]
        specs = [(u_frame, u_frame, u_den * u_den),
                 (u_frame, norm_frame, u_den * xden),
                 (norm_frame, norm_frame, xden * xden)]
        upper, perturb = [], []
        for left, right, den0 in specs:
            den = 2**104 * den0
            matrix, err = bound_weighted_bilinear(left, right, w, e, inverse)
            upper.append(spectral_upper(matrix, den))
            perturb.append(up_sqrt(Q(err, den**2), 1024))
        tangent2, mixed, normal2 = (u + err for u, err in zip(upper, perturb))

        s = (box_path / f"Seed{index}.lean").read_text()
        parse = lambda key: Q(*map(int, re.search(rf"^  {key} := \((\d+)/(\d+)\)", s, re.M).groups()))
        r = parse("r")
        budget = parse("budget")
        # Uniform robust error bounds. The projected tangent correction is at most 2^-15;
        # the frozen frame norm is at most 1+1/10^10.
        gap = Q(1, 32768)
        x = 1 + Q(1, 10**10)
        u = Q(1001, 1000)
        d2 = Q(7, 2)
        d3 = Q(5)
        b = 16
        tau = Q(1, 4096) * ((budget - Q(1, 2**18) - r * Q(1, 1024)) * 4096 / x // 1)
        tangent = tangent2 + b * d2 * gap * (2 * u + gap)
        both = mixed + b * d2 * gap * x
        residual = tangent * r**2 / 2 + b * d3 * (u * r)**3 / 6
        rate = Q(1, 2048) + both * r + normal2 * tau + b * d3 * x * (u*r + x*tau)**2 / 2
        phase = x * tau + Q(1, 2**18) + r * Q(1, 1024)
        margin = (1 - rate) * tau - residual
        print(index, "Hessians", *map(float, (tangent2, mixed, normal2)),
              "rate", float(rate), "margin", float(margin), flush=True)
        numbers[key] = {
            "hessian_midpoint_spectral_upper": list(map(str, upper)),
            "hessian_box_perturbation_upper": list(map(str, perturb)),
            "hessian_total_upper": list(map(str, (tangent2, mixed, normal2))),
            "rate_upper": str(rate), "residual_upper": str(residual), "tau": str(tau),
            "projected_self_mapping_margin": str(margin), "phase_margin": str(budget - phase),
        }
    if len(sys.argv) > 1:
        with Path(sys.argv[1]).open("x") as f:
            json.dump(numbers, f, indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
