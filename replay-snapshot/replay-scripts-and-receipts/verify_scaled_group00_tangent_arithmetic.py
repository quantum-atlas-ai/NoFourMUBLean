"""Check integer normalization against the independently recorded rational bounds."""

from fractions import Fraction as Q
import json
from pathlib import Path
import re

import check_fourier_group00_tangent as released

GRID = range(6)
PAIRS = [(i, j) for i in GRID for j in range(i + 1, 6)]
CORNERS = ((1, 1), (1, 2), (2, 1), (2, 2))


def read_original_frame(index):
    witness = (released.MUB6 / "FourierSeedEnclosures/Group00.lean").read_text().split(
        f"def seed{index} : Witness where\n", 1
    )[1]
    den, *nums = released.read_numbers(witness.split("  frame := ⟨", 1)[1].split("\n  radius :=", 1)[0])
    assert len(nums) == 146
    return den, [[[nums[24 * i + 4 * j + k] for k in range(4)] for j in GRID] for i in GRID]


def integer_frame(index, atlas, chart_scale=2**80):
    den, original = read_original_frame(index)
    target = released.dyadic_rows(atlas[index]["Mth"], 4, 4)
    adjusted = []
    correction = 0
    for k in range(4):
        phase = [[chart_scale * original[i][j][k] for j in GRID] for i in GRID]
        for a, (i, j) in enumerate(CORNERS):
            expected = target[a][k] * chart_scale
            assert expected.denominator == 1
            phase[i][j] += den * expected.numerator - released.dephase(phase, i, j)
        row_totals = list(map(sum, phase))
        column_totals = list(map(sum, zip(*phase)))
        total = sum(row_totals)
        centered = [[36 * phase[i][j] - 6 * row_totals[i] - 6 * column_totals[j] + total
                     for j in GRID] for i in GRID]
        assert all(sum(row) == 0 for row in centered)
        assert all(sum(col) == 0 for col in zip(*centered))
        for a, (i, j) in enumerate(CORNERS):
            assert released.dephase(centered, i, j) == 36 * chart_scale * den * target[a][k]
        correction += sum((centered[i][j] - 36 * chart_scale * original[i][j][k]) ** 2
                          for i in GRID for j in GRID)
        adjusted.append(centered)
    return 36 * chart_scale * den, adjusted, correction


def integer_weight(index):
    center = released.read_centers(released.JOINT / "PilotBox" / f"Seed{index}.lean")
    mids, widths = [], []
    for imag in (False, True):
        for i, j in PAIRS:
            mr, wr = [], []
            for (ar, ai), (br, bi) in zip(center[i], center[j]):
                a, b, c, d = tuple(int(x * 2**44) for x in (ar, ai, br, bi))
                mr.append(a * c + b * d if imag else a * d - b * c)
                wr.append(2**18 * (abs(a) + abs(b) + abs(c) + abs(d)) + 2**37)
            mids.append(mr)
            widths.append(wr)
    return mids, widths


def integer_derivative(x, weights, widths, p):
    i, j = PAIRS[p % 15]
    differences = [x[i][k] - x[j][k] for k in GRID]
    return (sum(a*b for a, b in zip(weights[p], differences)),
            sum(a*abs(b) for a, b in zip(widths[p], differences)))


def main():
    atlas = released.read_atlas()
    metadata = json.loads(released.RECEIPT.read_bytes())
    frame = released.MUB6 / "SeedAtlasFrozenFrameData.lean"
    basis = released.MUB6 / "SeedAtlasFrozenBasisData.lean"
    scale = 36 * int(re.search(r"^def denominator : ℤ := (\d+)$", basis.read_text(), re.M)[1])
    normals = [[[int(scale*x) for x in row] for row in column]
               for column in released.read_normal_columns(frame, basis)]
    for seed, record in metadata["seeds"].items():
        index = int(seed)
        den, adjusted, correction = integer_frame(index, atlas)
        assert Q(correction, den**2) == Q(record["frame_adjustment_frobenius_squared"])
        w, r = integer_weight(index)
        residual = sum((abs(mid) + rad)**2 for x in adjusted for p in range(30)
                       for mid, rad in [integer_derivative(x, w, r, p)])
        assert Q(residual, (den * 2**88)**2) == Q(record["gram_derivative_residual_frobenius_squared_upper"])
        actual = [[integer_derivative(x, w, r, p) for p in range(30)] for x in normals]
        inverse = record["left_inverse_numerators"]
        defect_scale = 2**104 * scale
        defect = 0
        for i, row in enumerate(inverse):
            for j, column in enumerate(actual):
                delta = int(i == j) * defect_scale - sum(b * mid for b, (mid, _) in zip(row, column))
                error = sum(abs(b) * rad for b, (_, rad) in zip(row, column))
                defect += (abs(delta) + error)**2
        assert Q(defect, defect_scale**2) == Q(record["left_inverse_defect_frobenius_squared_upper"])
        print(f"{index}: correction, residual, and normal defect agree exactly")


if __name__ == "__main__":
    main()
