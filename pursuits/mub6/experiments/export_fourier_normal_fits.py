"""Calculate outward rational errors of actual seed affine frames relative to the SC175 Fourier plane."""

import argparse
import ast
from fractions import Fraction
import gzip
import hashlib
import json
from math import isqrt
from pathlib import Path
import re
import tarfile

from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from export_fourier_seed_enclosures import NOTES, WITNESS_SHA


def horizontal(values):
    """Remove row means and column means in the published six-by-six coordinates."""
    mean = sum(values) / 36
    return [values[6*i+j] - sum(values[6*i:6*i+6])/6 - sum(values[j::6])/6 + mean
            for i in range(6) for j in range(6)]


def dot(left, right):
    return sum(x*y for x, y in zip(left, right, strict=True))


def fixed_axes():
    """Read all four 6 × 6 generators in the original SC175 integer-table order."""
    archive = NOTES.parent / "sources/no-four-mubs/nofour-827b4837.tar.gz"
    member = "kernel_atlas/lean/KernelAtlas/X/SC175/T2Data.lean"
    with tarfile.open(archive) as source:
        original = source.extractfile(member).read()
    if hashlib.sha256(original).hexdigest() != "2a87c45670d1b271f53d5b5f45b8b53995fce7e1889371f8327a176e17adc054":
        raise ValueError("unexpected released SC175 tangent data")
    table = original.decode()

    def field(name):
        matches = re.findall(r"^  " + name + r" := (.+)$", table, flags=re.MULTILINE)
        if len(matches) != 1:
            raise ValueError(f"expected one original tangent field {name}")
        return ast.literal_eval(matches[0])

    offset, denominator, packed = field("OT"), field("DT"), field("TpL")
    if (offset, denominator, len(packed)) != (2, 6, 144):
        raise ValueError("unexpected tangent frame layout")
    return [[Fraction(value-offset, denominator) for value in packed[36*k:36*(k+1)]] for k in range(4)]


def residual(matrix, coordinates, axes):
    return [x - dot(coordinates, column) for x, column in zip(matrix, zip(*axes), strict=True)]


def project(matrix, axes):
    """Apply the two inverse Gram blocks, then round the coefficients to a dyadic grid."""
    inner = [dot(v, matrix) for v in axes]
    scale = 2**20
    coeffs = [Fraction(round((2*inner[k]+inner[k ^ 1])*scale/3), scale) for k in range(4)]
    return coeffs, residual(matrix, coeffs, axes)


def bound(matrix):
    square = dot(matrix, matrix)
    grid = 10**6
    scaled = square * grid**2
    up = Fraction(isqrt(scaled.numerator // scaled.denominator) + 1, grid)
    if not square <= up**2:
        raise ArithmeticError("outward Frobenius bound failed")
    return up


def fit(seed, row, axes):
    pattern = [6*row['rows'][a] + row['columns'][b] for a in range(6) for b in range(6)]
    if sorted(pattern) != list(range(36)):
        raise ValueError("invalid source permutation")
    back = [pattern.index(i) for i in range(36)]
    lift = [row['rows'][a]*row['columns'][b] % 6 + 6*row['winding'][6*a+b]
            for a in range(6) for b in range(6)]
    phases = [decode_dyadic(x) for x in seed['P']]
    frame = [decode_dyadic(x) for x in seed['U']]
    radius, normal = (decode_dyadic(seed[k]) for k in ['r', 'n'])
    low = Fraction(314159265358979323846, 10**20)
    high = low + Fraction(1, 10**20)

    def center_at(pi):
        return horizontal([phases[j]-pi*lift[j]/3 for j in back])

    base, left = project(center_at(low), axes)
    base_bound = max(bound(left), bound(residual(center_at(high), base, axes)))
    dirs = [project(horizontal([frame[4*j+k] for j in back]), axes) for k in range(4)]
    slopes = [bound(gap) for _, gap in dirs]
    total = base_bound + radius*sum(slopes) + normal
    if total > Fraction(1, 50):
        raise ValueError(f"source seed {row['index']} exceeds its normal budget")
    return {"seed": row["index"], "base": [str(x) for x in base],
            "slope": [[str(x) for x in direction] for direction, _ in dirs],
            "base_bound": str(base_bound), "slope_bounds": [str(x) for x in slopes], "whole_bound": str(total)}


def release_fits():
    data = gzip.decompress((NOTES / 'fourier-seed-enclosures.json.gz').read_bytes())
    if hashlib.sha256(data).hexdigest() != WITNESS_SHA:
        raise ValueError("unexpected source Fourier enclosure archive")
    atlas = read_atlas()
    axes = fixed_axes()
    return [fit(atlas[r['index']], r, axes) for r in json.loads(data)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="destination for the exact fits in original atlas order")
    destination = parser.parse_args().output
    destination.write_text(json.dumps(release_fits(), indent=2) + '\n')
