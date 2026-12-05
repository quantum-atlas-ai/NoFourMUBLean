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
    total = 0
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
            for row in inverse:
                mu = sum(b * m for b, m in zip(row, mids))
                radius = sum(abs(b) * r for b, r in zip(row, radii))
                total += (abs(mu) + radius)**2
    return total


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
        energies = [
            Q(bound_weighted_bilinear(la, lb, w, e, inverse), (2**104 * den)**2)
            for la, lb, den in specs
        ]
        tangent2, mixed, normal2 = (up_sqrt(value, 1024) for value in energies)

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
            "hessian_box_squared_frobenius_upper": list(map(str, energies)),
            "dyadic_hessian_frobenius_upper": list(map(str, (tangent2, mixed, normal2))),
            "rate_upper": str(rate), "residual_upper": str(residual), "tau": str(tau),
            "projected_self_mapping_margin": str(margin), "phase_margin": str(budget - phase),
        }
    if len(sys.argv) > 1:
        with Path(sys.argv[1]).open("x") as f:
            json.dump(numbers, f, indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
