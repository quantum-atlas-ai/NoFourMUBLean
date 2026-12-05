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


def verify():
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
