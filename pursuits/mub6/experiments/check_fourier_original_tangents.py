"""Verify the 97 released tangent corrections and candidate normal left inverses."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from check_fourier_group00_quadratic import spectral_upper
from check_fourier_group00_tangent import (
    ADJUSTMENT_LIMIT, DEFECT_LIMIT, INVERSE_LIMIT, PROPOSAL_SCALE, RESIDUAL_LIMIT,
    adjust_tangent, dyadic_rows, gram_derivative, inverse_errors, read_atlas, read_normal_columns,
)
from check_fourier_original_quadratics import (
    BASIS, FRAME, NOTES, center_grid, check_centers, data_sha, normal_jacobian, read_gzip,
)
from export_fourier_wholeball_scalar_rows import published_indices

RECEIPT = NOTES / "fourier-97-physical-tangent-inputs.json.gz"


def check(index, row, center, normal_columns, witness):
    stored = dyadic_rows(row["U"], 36, 4)
    released = dyadic_rows(row["Mth"], 4, 4)
    tangents = [adjust_tangent(stored, released, k) for k in range(4)]
    adjustment = sum(error for _, error in tangents)
    residual = Fraction(0)
    for tangent, _ in tangents:
        mid, width = gram_derivative(tangent, center)
        residual += sum((abs(m) + w)**2 for m, w in zip(mid, width, strict=True))
    columns = witness["left_inverse_numerators"]
    assert witness["left_inverse_denominator"] == PROPOSAL_SCALE
    inverse = spectral_upper(columns, PROPOSAL_SCALE, 2**12,
                             known=witness["inverse_spectral_upper"])
    mids, radii = normal_jacobian(center, normal_columns)
    inverse_sq, defect = inverse_errors(columns, mids, radii)
    if adjustment > ADJUSTMENT_LIMIT**2 or residual > RESIDUAL_LIMIT**2 or defect > DEFECT_LIMIT**2:
        raise ValueError(f"the original tangent and normal defect bounds fail for seed {index}")
    values = {
        "tangent_change_squared": adjustment, "tangent_residual_squared": residual,
        "inverse_squared": inverse_sq, "identity_defect_squared": defect,
    }
    for name, value in values.items():
        assert Fraction(witness[name]) == value, (index, name)
    return inverse


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("centers", type=Path)
    parser.add_argument("--receipt", type=Path, default=RECEIPT)
    parser.add_argument("--seed", type=int, nargs="+", choices=published_indices())
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    centers = check_centers(json.loads(args.centers.read_bytes()))
    receipt = read_gzip(args.receipt)
    assert receipt["center_records_sha256"] == data_sha(centers)
    assert tuple(map(int, receipt["seeds"])) == tuple(published_indices())
    atlas = read_atlas()
    columns = read_normal_columns(FRAME, BASIS)
    ids = args.seed if args.seed else published_indices()
    norms = {i: check(i, atlas[i], center_grid(centers[str(i)]["tables"]), columns,
                      receipt["seeds"][str(i)]) for i in ids}
    exceptions = [i for i, value in norms.items() if value > INVERSE_LIMIT]
    print(f"Replayed {len(ids)} released tangent and normal inverse witnesses.")
    print(f"Maximum certified inverse bound: {max(norms.values())}.")
    print(f"Seeds whose verified bound exceeds {INVERSE_LIMIT}: {exceptions}")


if __name__ == "__main__":
    main()
