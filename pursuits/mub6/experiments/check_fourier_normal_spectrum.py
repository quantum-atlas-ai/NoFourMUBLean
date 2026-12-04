"""Check the integer Fourier-mode resolution against the 15 unordered row differences at F6."""

from collections import Counter
from itertools import combinations, product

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
    sigma = (1, -1, 1, -1, 1, -1)
    alpha = (1, -2, 1, 1, -2, 1)
    beta = (1, 1, -2, 1, 1, -2)
    for i, j in PIXELS:
        v0, v1 = sigma[i] * alpha[j], sigma[i] * beta[j]
        v2, v3 = alpha[i] * sigma[j], beta[i] * sigma[j]
        released = (v2 + v3, v3 - v2, v0 + v1, v1 - v0)
        modes = tuple(scale * WAVES[a][i] * WAVES[b][j] for a, b, scale in (
            (3, 5, 1), (4, 5, 3), (5, 3, 1), (5, 4, 3),
        ))
        if released != modes:
            raise ValueError(f"incorrect change of tangent frame at {(i, j)}")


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
