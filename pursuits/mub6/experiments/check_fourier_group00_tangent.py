"""Generate or replay exact rational tangent bounds at the four Group00 centers."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import re

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from export_fourier_chart_rows import render
from export_fourier_seed_enclosures import WITNESS_SHA


REPO = Path(__file__).resolve().parents[3]
PURSUIT = REPO / "pursuits/mub6"
MUB6 = REPO / "QatlibOpenQuestions/OpenQuestions/MUB6"
JOINT = PURSUIT / "formalization/joint/MUB6Joint"
RECEIPT = PURSUIT / "notes/fourier-group00-tangent-residuals.json"
SEEDS = (2346, 2569, 2598, 2634)
CORNERS = ((1, 1), (1, 2), (2, 1), (2, 2))
ENTRY_ERROR = Fraction(1, 2**26)
ADJUSTMENT_LIMIT = Fraction(1, 2**30)
RESIDUAL_LIMIT = Fraction(1, 2**20)
INVERSE_LIMIT = 16
DEFECT_LIMIT = Fraction(1, 2048)
FRAME_BOUND = 1 + Fraction(1, 10**10)
PROPOSAL_SCALE = 2**16


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_numbers(source):
    return [int(n) for n in re.findall(r"-?\d+", source)]


def dyadic_rows(values, rows, columns):
    assert len(values) == rows * columns
    exact = [decode_dyadic(value) for value in values]
    return [exact[start : start + columns] for start in range(0, len(exact), columns)]


def read_centers(path):
    reals, rest = path.read_text().split("  re := Matrix.of ![", 1)[1].split(
        "\n  im := Matrix.of ![", 1
    )
    imags = rest.split("\n  yr := Matrix.of ![", 1)[0]
    real, imag = map(read_numbers, (reals, imags))
    assert len(real) == len(imag) == 36
    return [
        [(Fraction(real[k], 2**44), Fraction(imag[k], 2**44)) for k in range(i, i + 6)]
        for i in range(0, 36, 6)
    ]


def read_normal_columns(frame_path, basis_path):
    raw_scale = re.search(r"^def denominator : ℤ := (\d+)$", basis_path.read_text(), re.M)
    body = frame_path.read_text().split("def expanded : Fin 6 → Fin 6 → I → ℤ := ![", 1)[1]
    values = read_numbers(body.split("\ndef xnum", 1)[0])
    assert len(values) == 36 * 21
    coefficients = [Fraction(value, 36 * int(raw_scale[1])) for value in values]
    return [
        [[coefficients[21 * (6 * i + j) + k] for j in range(6)] for i in range(6)]
        for k in range(21)
    ]


def squared_norm(values):
    return sum(value**2 for value in values)


def dephase(matrix, i, j):
    return matrix[i][j] - matrix[i][0] - matrix[0][j] + matrix[0][0]


def adjust_tangent(stored, frame, k):
    original = [[stored[6 * i + j][k] for j in range(6)] for i in range(6)]
    patched = [row.copy() for row in original]
    for a, (i, j) in enumerate(CORNERS):
        patched[i][j] += frame[a][k] - dephase(original, i, j)
    row_means = [sum(row) / 6 for row in patched]
    col_means = [sum(column) / 6 for column in zip(*patched)]
    mean = sum(row_means) / 6
    adjusted = [
        [patched[i][j] - row_means[i] - col_means[j] + mean for j in range(6)]
        for i in range(6)
    ]
    assert all(sum(row) == 0 for row in adjusted)
    assert all(sum(col) == 0 for col in zip(*adjusted))
    assert all(dephase(adjusted, i, j) == frame[a][k] for a, (i, j) in enumerate(CORNERS))
    return adjusted, squared_norm(
        adjusted[i][j] - original[i][j] for i in range(6) for j in range(6)
    )


def gram_derivative(direction, center):
    """Interval bounds on the real and imaginary parts for the 15 upper row pairs."""
    reals, imags, radii = [], [], []
    for i in range(6):
        for j in range(i + 1, 6):
            real = imag = width = Fraction(0)
            for k, ((a, b), (c, d)) in enumerate(zip(center[i], center[j])):
                weight = direction[i][k] - direction[j][k]
                real += weight * (a * c + b * d)
                imag += weight * (b * c - a * d)
                width += abs(weight) * (ENTRY_ERROR * (abs(a) + abs(b) + abs(c) + abs(d))
                                        + 2 * ENTRY_ERROR**2)
            # The Gram derivative is i times the weighted complex product.
            reals.append(-imag)
            imags.append(real)
            radii.append(width)
    return reals + imags, radii + radii


def propose_inverse(matrix):
    """Round the exact solution of the normal equations to a dyadic matrix."""
    transposed = list(zip(*matrix))
    size = len(transposed)
    augmented = [
        [sum(a * b for a, b in zip(row, col)) for col in transposed] + list(row)
        for row in transposed
    ]
    for i, row in enumerate(augmented):
        pivot = row[i]
        assert pivot > 0
        augmented[i] = [value / pivot for value in row]
        for j, other in enumerate(augmented):
            if i != j:
                augmented[j] = [a - other[i] * b for a, b in zip(other, augmented[i])]
    return [[round(value * PROPOSAL_SCALE) for value in row[size:]] for row in augmented]


def inverse_errors(numerators, mids, radii):
    assert len(numerators) == 21
    assert all(len(row) == 30 and all(type(x) is int for x in row) for row in numerators)
    inverse = [[Fraction(x, PROPOSAL_SCALE) for x in row] for row in numerators]
    inverse_sq = squared_norm(x for row in inverse for x in row)
    defect_sq = Fraction(0)
    for i, row in enumerate(inverse):
        for j, (mid, rad) in enumerate(zip(zip(*mids), zip(*radii))):
            center = sum(weight * value for weight, value in zip(row, mid))
            width = sum(abs(weight) * value for weight, value in zip(row, rad))
            defect_sq += (abs(int(i == j) - center) + width)**2
    return inverse_sq, defect_sq


def check_inverse(numerators, mids, radii):
    inverse_sq, defect_sq = inverse_errors(numerators, mids, radii)
    assert inverse_sq <= INVERSE_LIMIT**2
    assert defect_sq <= DEFECT_LIMIT**2
    return inverse_sq, defect_sq


def certificate(previous):
    library_group = MUB6 / "FourierSeedEnclosures/Group00.lean"
    chart_group = JOINT / "Mixed/ChartRows/Group00.lean"
    frame_data = MUB6 / "SeedAtlasFrozenFrameData.lean"
    basis_data = MUB6 / "SeedAtlasFrozenBasisData.lean"
    norm_data = MUB6 / "SeedAtlasFrozenFrameNorm.lean"
    center_core = JOINT / "PilotBox/Core.lean"
    row_pairs = MUB6 / "SeedAtlasRowPairs.lean"
    witnesses = gzip.decompress((PURSUIT / "notes/fourier-seed-enclosures.json.gz").read_bytes())
    assert hashlib.sha256(witnesses).hexdigest() == WITNESS_SHA
    groups = json.loads(witnesses)[:4]
    assert tuple(group["index"] for group in groups) == SEEDS
    atlas = read_atlas()
    assert chart_group.read_text() == render(0, groups, atlas)
    assert "def frameBound : ℚ := 1+1/10^10" in norm_data.read_text()
    assert "def xscale : ℤ := 36*denominator" in frame_data.read_text()
    assert "def dyadic (a : ℤ) : ℚ := (a:ℚ)/2^44" in center_core.read_text()
    assert "(box s (1/2^26) i j).Mem" in center_core.read_text()
    rows = ",".join(f"({i},{j})" for i in range(6) for j in range(i + 1, 6))
    assert f"def rows : P → I6 × I6 := ![{rows}]" in row_pairs.read_text()
    assert "i.val < (15:ℕ)" in row_pairs.read_text()

    library_source = library_group.read_text()
    columns = read_normal_columns(frame_data, basis_data)
    result = {
        "source_sha256": {
            str(path.relative_to(REPO)): sha(path)
            for path in (library_group, chart_group, frame_data, basis_data, norm_data, center_core,
                         row_pairs)
        },
        "complex_box_coordinate_error": str(ENTRY_ERROR),
        "frame_adjustment_limit": str(ADJUSTMENT_LIMIT),
        "gram_derivative_residual_limit": str(RESIDUAL_LIMIT),
        "left_inverse_frobenius_limit": INVERSE_LIMIT,
        "left_inverse_defect_limit": str(DEFECT_LIMIT),
        "left_inverse_denominator": PROPOSAL_SCALE,
        "conditional_tangent_error_limit": "1/32768",
        "seeds": {},
    }

    # For the normal coordinates v of the difference between the true and adjusted
    # tangents, Av is the negative Gram residual. Then
    # (1 - defect) * ‖v‖ ≤ ‖B‖ * ‖Av‖ by the triangle inequality.
    assert ADJUSTMENT_LIMIT + FRAME_BOUND * INVERSE_LIMIT * RESIDUAL_LIMIT / (
        1 - DEFECT_LIMIT
    ) <= Fraction(1, 32768)

    for index in SEEDS:
        row = atlas[index]
        stored = dyadic_rows(row["U"], 36, 4)
        seed_frame = dyadic_rows(row["Mth"], 4, 4)
        witness = library_source.split(f"def seed{index} : Witness where\n", 1)[1]
        data = witness.split("  frame := ⟨", 1)[1].split("\n  radius :=", 1)[0]
        den, *nums = read_numbers(data)
        assert len(nums) == 146
        assert [x for row in stored for x in row] == [Fraction(x, den) for x in nums[:144]]

        center_file = JOINT / "PilotBox" / f"Seed{index}.lean"
        center = read_centers(center_file)
        tangents = [adjust_tangent(stored, seed_frame, k) for k in range(4)]
        adjust_sq = sum(error for _, error in tangents)
        residual_sq = Fraction(0)
        for tangent, _ in tangents:
            mids, radii = gram_derivative(tangent, center)
            residual_sq += squared_norm(abs(x) + r for x, r in zip(mids, radii))
        assert adjust_sq <= ADJUSTMENT_LIMIT**2
        assert residual_sq <= RESIDUAL_LIMIT**2

        mids, radii = zip(*(gram_derivative(column, center) for column in columns))
        matrix, entry_radii = list(zip(*mids)), list(zip(*radii))
        key = str(index)
        numerators = (previous["seeds"][key]["left_inverse_numerators"] if previous
                      else propose_inverse(matrix))
        inverse_sq, defect_sq = check_inverse(numerators, matrix, entry_radii)
        result["seeds"][key] = {
            "center_module_sha256": sha(center_file),
            "frame_adjustment_frobenius_squared": str(adjust_sq),
            "gram_derivative_residual_frobenius_squared_upper": str(residual_sq),
            "left_inverse_frobenius_squared": str(inverse_sq),
            "left_inverse_defect_frobenius_squared_upper": str(defect_sq),
            "left_inverse_numerators": numerators,
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, default=RECEIPT)
    parser.add_argument("--generate", action="store_true", help="write a new receipt")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    previous = None if args.generate else json.loads(args.receipt.read_bytes())
    result = certificate(previous)
    if args.generate:
        with args.receipt.open("x") as out:
            json.dump(result, out, separators=(",", ":"))
            out.write("\n")
    else:
        assert result == previous, "receipt does not match the exact replay"
    print("Verified rational tangent estimates for " + ", ".join(map(str, SEEDS)))


if __name__ == "__main__":
    main()
