"""Replay the physical Fourier continuation estimates at the original published ball radii."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path

from check_atlas_tangent_norms import EXPECTED_SHA256, gram_gap_positive, scaled_integers
from check_fourier_center_rectangles import summary
from check_fourier_group00_quadratic import (
    CENTER_SCALE, calc_one, delta_columns, scaled_columns, spectral_upper, up_sqrt,
)
from check_fourier_group00_tangent import (
    MUB6, PROPOSAL_SCALE, PURSUIT, RECEIPT, gram_derivative, inverse_errors,
    propose_inverse, read_atlas, read_normal_columns, sha,
)
from check_seed_atlas_cap_rows import decode_dyadic
from export_fourier_wholeball_scalar_rows import bounds, published_indices

NOTES = PURSUIT / "notes"
SCALARS = NOTES / "fourier-97-wholeball-scalar-witnesses.json.gz"
NORMS = NOTES / "atlas-tangent-norm-bounds.json.gz"
FRAME = MUB6 / "SeedAtlasFrozenFrameData.lean"
BASIS = MUB6 / "SeedAtlasFrozenBasisData.lean"


def read_gzip(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def data_sha(value):
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def check_centers(source):
    published = json.loads((NOTES / "fourier-97-center-rectangle-and-gauge-preflight.json").read_bytes())
    assert published["atlas_sha256"] == EXPECTED_SHA256
    records = source["records"]
    assert list(map(int, records)) == published_indices()
    assert summary(records) == {k: published[k] for k in ("maxima", "witnesses")}
    return records


def center_grid(tables):
    return [[(Fraction(a, CENTER_SCALE), Fraction(b, CENTER_SCALE))
               for a, b in zip(real, imag, strict=True)]
              for real, imag in zip(tables["re"], tables["im"], strict=True)]


def normal_jacobian(center, normal_columns):
    mid_cols, rad_cols = zip(*(gram_derivative(col, center) for col in normal_columns), strict=True)
    return list(zip(*mid_cols, strict=True)), list(zip(*rad_cols, strict=True))


def check_one(index, tables, raw, scalar, norm_bounds, inverse, normal, previous=None):
    center = center_grid(tables)
    normal_denom, normal_columns, deltas = normal
    mids, radii = normal_jacobian(center, normal_columns)
    if inverse is None:
        inverse = propose_inverse(mids)
    upper = spectral_upper(inverse, PROPOSAL_SCALE, 2**12)
    _, defect_sq = inverse_errors(inverse, mids, radii)
    defect = up_sqrt(defect_sq, 1, 2**27)

    published = bounds(scalar)
    assert published["r"] == decode_dyadic(raw["r"])
    assert published["budget"] == decode_dyadic(raw["n"])
    scale, rows, _, cap = scaled_integers(raw, norm_bounds)
    assert gram_gap_positive(rows, cap)
    ball = (published["r"], published["budget"], Fraction(cap, scale), sha(SCALARS))
    data = calc_one(index, {"left_inverse_numerators": inverse}, {index: raw}, deltas,
                    normal_denom, previous, center=center, ball=ball,
                    inverse_bound=upper, inverse_defect=defect)
    return {"inverse_matrix_sha256": data_sha(inverse), "inverse_norm_upper": str(upper),
            "normal_defect_upper": str(defect), "bounds": data}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("centers", type=Path, help="full output of check_fourier_center_rectangles.py")
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--seed", type=int, nargs="+", choices=published_indices())
    parser.add_argument("--replay", action="store_true", help="verify and compare with a recorded result")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")

    centers = check_centers(json.loads(args.centers.read_bytes()))
    scalars = {row["seed_index"]: row for row in read_gzip(SCALARS)}
    norms = read_gzip(NORMS)
    assert norms["atlas_sha256"] == EXPECTED_SHA256
    group00 = json.loads(RECEIPT.read_bytes())["seeds"]
    atlas = read_atlas()
    columns = read_normal_columns(FRAME, BASIS)
    denominator, integer_columns = scaled_columns(columns)
    normal = denominator, columns, delta_columns(integer_columns)
    prior = json.loads(args.receipt.read_bytes()) if args.replay else None
    selected = args.seed if args.seed else published_indices()
    source_hashes = {path.name: sha(path) for path in (SCALARS, NORMS, FRAME, BASIS)}
    source_hashes["center_records"] = data_sha(centers)
    output = {"kernel_verified": False, "source_sha256": source_hashes, "seeds": {}}
    for index in selected:
        key = str(index)
        witness = group00.get(key)
        inverse = witness["left_inverse_numerators"] if witness else None
        previous = prior["seeds"][key]["bounds"] if prior else None
        output["seeds"][key] = check_one(index, centers[key]["tables"], atlas[index], scalars[index],
                                         norms["bounds"][index], inverse, normal, previous)
    if prior is not None:
        expected = {key: prior["seeds"][key] for key in output["seeds"]}
        assert output == {**prior, "seeds": expected}
    else:
        with args.receipt.open("x") as target:
            json.dump(output, target, indent=2)
            target.write("\n")


if __name__ == "__main__":
    main()
