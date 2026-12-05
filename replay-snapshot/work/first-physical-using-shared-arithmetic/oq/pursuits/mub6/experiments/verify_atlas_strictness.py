"""Independently check the Laurent coefficients and six direct source-coordinate tensor evaluations."""

import argparse
import itertools
import math
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys

from flint import fmpz_poly

from check_atlas_strictness import check, setup
from check_atlas_tangent_norms import UPSTREAM, read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from check_seed0_full_radius_strictness import source_polynomial


def verify_polynomial():
    """The frequency box [-4,4]^4 embeds bijectively into the cyclic ring of length 9^4."""
    D = 9**4
    X = fmpz_poly([0, 1])
    mod = X**D - 1

    def M(x, y):
        return (x * y) % mod

    def star(f):
        coeff = list(f.coeffs()) + [0] * (D - len(f))
        return fmpz_poly([coeff[0], *reversed(coeff[1:])])

    p = [X ** (9**i) for i in range(4)]
    a, b, c, d = p
    s = -(1 + a + b)
    t = -(1 + c + d)
    rho = -(1 + M(c, star(a)) + M(d, star(b)))
    x, y, z = (M(v, star(v)) for v in [s, t, rho])
    q = x + y + z
    j = M(M(s, rho), star(t))
    j += star(j)
    g = 27 - 3 * q + j
    e = 9 - q + j
    chi = M(x, y) + M(x, z) + M(y, z) - M(M(x, y), z) - M(q - 9, q - 18) + M(q - 15, j)
    result = 4 * M(M(g, g), e) - M(chi, chi)
    tab = {}
    for n in itertools.product(range(-4, 5), repeat=4):
        value = int(result[sum(t * 9**i for i, t in enumerate(n)) % D])
        if value:
            tab[n] = value
    if tab != source_polynomial():
        raise ValueError("the cyclic polynomial and Laurent coefficients disagree")
    return tab


sc = 2**50
bound = 2**40
eps = Q(1, 2**29)


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def upper(q):
    x = math.isqrt((q.numerator * bound**2) // q.denominator)
    return x + (x * x * q.denominator < q.numerator * bound**2)


def direct(row, tab, kbins):
    """Compute moments after transforming each frequency into the original ellipsoid coordinates."""
    cs = []
    for t in row["theta0"]:
        x = decode_dyadic(t)
        z = kbins.cis_round(x, 34, 26)
        cs.append(tuple(Q(a, 2**34) for a in z))
    r = decode_dyadic(row["r"])
    B = [decode_dyadic(x) * r for x in row["Mth"]]
    denom = max(x.denominator for x in B)
    v = [int(x * denom) for x in B]
    modes = [
        (k, c if not any(k) else 2 * c)
        for k, c in tab.items()
        if k >= tuple(-x for x in k)
    ]
    terms = []
    tail = 0
    for k, c in modes:
        z = (Q(1), Q(0))
        for j, n in enumerate(k):
            t = cs[j][0], cs[j][1] if n >= 0 else -cs[j][1]
            for _ in range(abs(n)):
                z = mul(z, t)
        re, im = (math.floor(t * sc + Q(1, 2)) for t in z)
        direction = tuple(sum(k[j] * v[4 * j + h] for j in range(4)) for h in range(4))
        rad = upper(Q(sum(a * a for a in direction), denom**2))
        tail += abs(c) * rad**5
        terms.append((c * re, c * im, direction))
    center = sum(x[0] for x in terms)
    parts = []
    for k in range(1, 5):
        sq = 0
        for indices in itertools.combinations_with_replacement(range(4), k):
            moment = sum(t[k % 2] * math.prod(t[2][j] for j in indices) for t in terms)
            sq += moment**2 * (
                math.factorial(k)
                // math.prod(math.factorial(indices.count(j)) for j in range(4))
            )
        parts.append(upper(Q(sq, (sc * denom**k * math.factorial(k)) ** 2)))
    lo = (
        Q(center, sc)
        - Q(sum(parts), bound)
        - (1 + eps) * Q(tail, 120 * bound**5)
        - 5038848 * eps
    )
    if lo <= Q(1, 2):
        raise ValueError("the direct tensor lower bound is too small")
    return center, parts, tail, lo


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    root = args.upstream.resolve()
    rev = subprocess.check_output(
        ["git", "-C", root, "rev-parse", "HEAD"], text=True
    ).strip()
    if rev != UPSTREAM:
        raise ValueError("unexpected upstream revision")
    subprocess.run(
        [
            "git",
            "-C",
            root,
            "diff",
            "--exit-code",
            "HEAD",
            "--",
            "kernel_atlas/generators/kbins.py",
        ],
        check=True,
    )
    sys.path.insert(0, str(root / "kernel_atlas/generators"))
    import kbins

    tab = verify_polynomial()
    print(len(tab), "Laurent coefficients agree")
    rows = read_atlas()
    inputs = setup()
    for i in (0, 410, 668, 2050, 2728, 2774):
        result = direct(rows[i], tab, kbins)
        if result != check(rows[i], *inputs):
            raise ValueError(f"moments or remainder differ at seed {i}")
        print("seed", i, "direct tensor lower bound", result[-1])


if __name__ == "__main__":
    main()
