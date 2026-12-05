"""Bound the original seed discriminant on each full ellipsoid with integer Fourier moments."""

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from math import factorial, isqrt, prod

from flint import fmpz_mat

from check_atlas_center_norms import BITS, EPS, ORDER, SCALE, rounded_phase
from check_atlas_tangent_norms import read_atlas
from check_seed0_full_radius_strictness import source_polynomial
from check_seed_atlas_cap_rows import decode_dyadic


CHAR_SCALE = 2**50
CHAR_ERROR = Fraction(1, 2**29)
BOUND_SCALE = 2**40
DIM = range(4)


def times(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def character_table(theta, modes):
    """Round each product once after multiplying the four rounded base phases exactly."""
    if len(theta) != 4 or any(abs(x) > 4 for x in theta):
        raise ValueError("unexpected source radian angle")
    tables = []
    for i, x in enumerate(theta):
        z = rounded_phase(x)
        powers = {0: (1, 0)}
        for j in range(1, 1 + max(abs(n[i]) for n, _ in modes)):
            real, imag = powers[j] = times(powers[j - 1], z)
            powers[-j] = real, -imag
        tables.append(powers)
    chars = []
    for n, _ in modes:
        z = times(
            times(tables[0][n[0]], tables[1][n[1]]),
            times(tables[2][n[2]], tables[3][n[3]]),
        )
        den = 1 << (BITS * sum(map(abs, n)))
        chars.append(tuple((2 * CHAR_SCALE * v + den) // (2 * den) for v in z))
    return chars


def setup():
    coefficients = source_polynomial()
    if any(
        coefficients.get(tuple(-a for a in n)) != c for n, c in coefficients.items()
    ):
        raise ValueError("the published circuit must be real on the unit torus")
    modes = [
        (n, c if not any(n) else 2 * c)
        for n, c in sorted(coefficients.items())
        if n >= tuple(-a for a in n)
    ]
    degree = max(sum(map(abs, n)) for n, _ in modes)
    if (
        Fraction(4, ORDER + 1) > Fraction(1, 2)
        or Fraction(2 * 4**ORDER, factorial(ORDER)) + Fraction(1, SCALE) > EPS
        or (1 + EPS) ** degree - 1 + Fraction(1, CHAR_SCALE) > CHAR_ERROR
    ):
        raise ValueError("Taylor and character enclosures exceed the assigned error")
    matrices = []
    orders = []
    for k in range(5):
        indices = list(itertools.combinations_with_replacement(DIM, k))
        matrix = [[c * prod(n[i] for i in idx) for idx in indices] for n, c in modes]
        matrices.append(fmpz_mat(matrix))
        position = {idx: j for j, idx in enumerate(indices)}
        orders.append(
            [position[tuple(sorted(idx))] for idx in itertools.product(DIM, repeat=k)]
        )
    return modes, matrices, orders


def upper_root(square, denominator):
    """Return the least integer u such that sqrt(square)/denominator ≤ u / 2^40."""
    n = square * BOUND_SCALE**2
    d = denominator**2
    q = isqrt(n // d)
    return q + (q * q * d < n)


def transform(values, frame, order):
    """Contract every input axis of an ordered derivative tensor with the original scaled frame."""
    blocks = range(0, len(values), 4)
    for _ in range(order):
        values = [
            sum(frame[i][j] * values[b + i] for i in DIM) for j in DIM for b in blocks
        ]
    return values


def check(seed, modes, matrices, orders):
    theta = list(map(decode_dyadic, seed["theta0"]))
    radius = decode_dyadic(seed["r"])
    if radius <= 0 or len(seed["Mth"]) != 16:
        raise ValueError("unexpected source ellipsoid")
    scaled = [radius * decode_dyadic(x) for x in seed["Mth"]]
    den = max(x.denominator for x in scaled)
    flat = [int(x * den) for x in scaled]
    if any(Fraction(a, den) != x for a, x in zip(flat, scaled)):
        raise ValueError("inexact frame conversion")
    frame = [flat[i : i + 4] for i in range(0, 16, 4)]
    chars = character_table(theta, modes)
    real, imag = (fmpz_mat([list(row)]) for row in zip(*chars))
    components = [real, -imag, -real, imag, real]
    center = int((real * matrices[0])[0, 0])
    terms = []
    for k in range(1, 5):
        moments = [int(n) for n in (components[k] * matrices[k]).entries()]
        entries = transform([moments[i] for i in orders[k]], frame, k)
        terms.append(
            upper_root(sum(x * x for x in entries), CHAR_SCALE * den**k * factorial(k))
        )
    tail = 0
    for n, c in modes:
        direction = [sum(n[i] * frame[i][j] for i in DIM) for j in DIM]
        length = upper_root(sum(a * a for a in direction), den)
        tail += abs(c) * length**5
    weights = sum(abs(c) for _, c in modes)
    lower = (
        Fraction(center, CHAR_SCALE)
        - Fraction(sum(terms), BOUND_SCALE)
        - (1 + CHAR_ERROR) * Fraction(tail, factorial(5) * BOUND_SCALE**5)
        - weights * CHAR_ERROR
    )
    return center, terms, tail, lower


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, choices=range(2775), metavar="0..2774")
    args = p.parse_args()
    data = read_atlas()
    if len(data) != 2775:
        raise ValueError("wrong number of source records")
    indices = range(len(data)) if args.seed is None else [args.seed]
    modes, matrices, orders = setup()
    digest = hashlib.sha256()
    minimum = None
    for i in indices:
        center, terms, tail, lower = check(data[i], modes, matrices, orders)
        if lower <= Fraction(1, 2):
            raise ValueError(f"seed {i} failed the strict half-unit lower bound")
        if minimum is None or lower < minimum[0]:
            minimum = lower, i
        digest.update(
            json.dumps([i, center, terms, tail], separators=(",", ":")).encode("ascii")
            + b"\n"
        )
    print(
        json.dumps(
            {
                "seeds": len(indices),
                "real_modes": len(modes),
                "absolute_coefficient_sum": sum(abs(c) for _, c in modes),
                "minimum_source_index": minimum[1],
                "minimum_lower_numerator": minimum[0].numerator,
                "minimum_lower_denominator": minimum[0].denominator,
                "bounds_sha256": digest.hexdigest(),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
