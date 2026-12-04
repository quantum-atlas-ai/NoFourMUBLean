"""Check the integer Fourier-mode resolution against the 15 unordered row differences at F6."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re

ROWS = range(6)
PIXELS = list(product(ROWS, repeat=2))
COSINE = (2, 1, -1, -2, -1, 1)  # 2*cos(2*pi*k/6)
WAVES = (
    (1, 1, 1, 1, 1, 1),
    COSINE,
    (0, 1, 1, 0, -1, -1),
    (2, -1, -1, 2, -1, -1),
    (0, 1, -1, 0, 1, -1),
    (1, -1, 1, -1, 1, -1),
)
FREQUENCIES = (0, 1, 1, 2, 2, 3)
SIGMA = (1, -1, 1, -1, 1, -1)
ALPHA = (1, -2, 1, 1, -2, 1)
BETA = (1, 1, -2, 1, 1, -2)
TANGENT_FRAME = ((SIGMA, ALPHA), (SIGMA, BETA), (ALPHA, SIGMA), (BETA, SIGMA))


def doubled_gram(p, q):
    """Twice the real inner product of two columns of the physical row-pair derivative."""
    i, j = p
    k, ell = q
    return sum(
        ((a == i) - (b == i))
        * ((a == k) - (b == k))
        * COSINE[((a - b) * (j - ell)) % 6]
        for a, b in combinations(ROWS, 2)
    )


def relative_coefficients(a, b, p):
    """Return the numerators of the real and sqrt(3)-scaled imaginary coefficients over four."""
    i, j = p
    sign = (a == i) - (b == i)
    u, v = (a * j) % 6, (b * j) % 6
    ca, cb = COSINE[u], COSINE[v]
    sa, sb = WAVES[2][u], WAVES[2][v]
    return sign * (ca * cb + 3 * sa * sb), sign * (sa * cb - ca * sb)


def ordered_gram_numerator(p, q):
    """Use all ordered physical row pairs, as the published outNorm does before division by two."""
    total = 0
    for a, b in PIXELS:
        rp, ip = relative_coefficients(a, b, p)
        rq, iq = relative_coefficients(a, b, q)
        total += rp * rq + 3 * ip * iq
    return total


def verify_released_frame():
    """Identify the four zero modes with the generators from NoFourMUBs.X.Frame."""
    for i, j in PIXELS:
        v0, v1, v2, v3 = (a[i] * b[j] for a, b in TANGENT_FRAME)
        released = (v2 + v3, v3 - v2, v0 + v1, v1 - v0)
        modes = tuple(scale * WAVES[a][i] * WAVES[b][j] for a, b, scale in (
            (3, 5, 1), (4, 5, 3), (5, 3, 1), (5, 4, 3),
        ))
        if released != modes:
            raise ValueError(f"incorrect change of tangent frame at {(i, j)}")


def permutation_sign(p):
    return (-1) ** sum(p[i] > p[j] for i, j in combinations(range(len(p)), 2))


def signature_frequencies():
    """Expand the published permanent times squared determinant times conjugate product."""
    perms = tuple(permutations(range(3)))
    terms = Counter()
    for a, b, c in product(perms, repeat=3):
        exponents = [-1] * 9
        for p in (a, b, c):
            for i, j in enumerate(p):
                exponents[3 * i + j] += 1
        terms[tuple(exponents)] += permutation_sign(b) * permutation_sign(c)
    terms = {key: value for key, value in terms.items() if value}
    if len(terms) != 55:
        raise ValueError("incorrect Fourier side-signature expansion")
    return terms


def edge_origin_readouts():
    """Check the four published F6-012 phase and signature derivatives at the Fourier center."""
    lean = Path(__file__).resolve().parents[1] / "formalization/joint/MUB6Joint/SideSigns/Spectrum.lean"
    table = lean.read_text().split("def modeKey", 1)[1].split("private def tones", 1)[0]
    modes = [tuple(map(int, row)) for row in re.findall(r"\((-?\d+), (-?\d+), (-?\d+), (-?\d+)\)", table)]
    if len(modes) != 24:
        raise ValueError("incorrect audited side-signature mode count")
    center = tuple(i * (j + 3) % 6 for i, j in product(range(3), repeat=2))
    free_center = (1, 2, 2, 4)
    def cosine_at(key, base):
        return COSINE[sum(a * b for a, b in zip(key, base)) % 6]

    gradient = tuple(-sum(cosine_at(key, free_center) * key[j] for key in modes) for j in range(4))
    if gradient != (-24, 12, 12, -6):
        raise ValueError("incorrect signed readout gradient in the four side-block angles")

    frequencies = signature_frequencies()
    columns = []
    for row, col in TANGENT_FRAME:
        def cross(i, j, offset):
            return Fraction((row[i] - row[0]) * (col[j + offset] - col[offset]), 6)

        velocity = tuple(Fraction(row[i] * col[j + 3], 6) for i, j in product(range(3), repeat=2))
        full = -sum(
            coefficient * cosine_at(key, center) * sum(a * b for a, b in zip(key, velocity))
            for key, coefficient in frequencies.items()
        )
        dephased = sum(g * cross(i, j, 3) for g, (i, j) in zip(gradient, product((1, 2), repeat=2)))
        if full != dephased:
            raise ValueError("the physical and dephased signature derivatives disagree")
        columns.append((cross(1, 1, 0), cross(1, 2, 0), cross(2, 1, 0), full))
    matrix = tuple(zip(*columns))
    expected = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, 0, 1), (-24, 12, 24, -12))
    if matrix != expected:
        raise ValueError("incorrect original F6-012 tangent Jacobian")
    det = sum(permutation_sign(p) * prod(matrix[i][p[i]] for i in range(4)) for p in permutations(range(4)))
    if det != -48:
        raise ValueError("incorrect determinant of the original F6-012 tangent Jacobian")
    return {"signed_gradient": list(gradient), "matrix": [list(row) for row in expected], "determinant": int(det)}


def verify():
    verify_released_frame()
    modes = []
    for a, b in PIXELS:
        v = [WAVES[a][i] * WAVES[b][j] for i, j in PIXELS]
        norm = sum(x * x for x in v)
        eigenvalue = 12 - 6 * COSINE[(FREQUENCIES[a] * FREQUENCIES[b]) % 6]
        quotient, remainder = divmod(144, norm)
        if remainder:
            raise ValueError("the projector denominator is too small")
        modes.append((quotient, eigenvalue, v))

    for p, (i, j) in enumerate(PIXELS):
        for q, (k, ell) in enumerate(PIXELS):
            direct = doubled_gram((i, j), (k, ell))
            closed = (
                (10 if j == ell else -2)
                if i == k
                else -COSINE[((i - k) * (j - ell)) % 6]
            )
            identity = sum(scale * v[p] * v[q] for scale, _, v in modes)
            diagonalized = sum(scale * lam * v[p] * v[q] for scale, lam, v in modes)
            if (
                closed != direct
                or ordered_gram_numerator((i, j), (k, ell)) != 16 * direct
                or identity != 144 * (p == q)
                or diagonalized != 144 * direct
            ):
                raise ValueError(f"incorrect Gram or projector entry at {p}, {q}")
    spectrum = Counter(lam for _, lam, _ in modes)
    if spectrum != {0: 15, 6: 4, 18: 12, 24: 5}:
        raise ValueError("incorrect multiplicities")
    return sorted(spectrum.items())


if __name__ == "__main__":
    print("2 J^T J eigenvalues and multiplicities:", verify())
    print("F6-012 tangent readout:", edge_origin_readouts())
