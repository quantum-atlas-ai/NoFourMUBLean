"""Standalone integer/FLINT discriminant audit. Reads the pinned source archive directly."""

import argparse, gzip, hashlib, itertools, json, math, re
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from flint import fmpz_mat

ORDER = range(4)
F = 2**34
C = 2**50
G = 2**40
ERR = Q(1, 2**29)
PIN = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"


# Laurent group ring represented as sparse INTEGER exponents of one generator, with no reduction modulo anything.
def add(*terms):
    r = Counter()
    for m, s in terms:
        for k, v in s.items():
            r[k] += m * v
    return {k: v for k, v in r.items() if v}


def mul(*terms):
    out = {0: 1}
    for s in terms:
        r = Counter()
        for k, v in s.items():
            for j, u in out.items():
                r[j + k] += v * u
        out = {k: v for k, v in r.items() if v}
    return out


def adj(poly):
    return {-k: v for k, v in poly.items()}


def atoms():
    one = {0: 1}
    a, b, c, d = [{16**j: 1} for j in ORDER]
    s = add((-1, one), (-1, a), (-1, b))
    t = add((-1, one), (-1, c), (-1, d))
    rho = add((-1, one), (-1, mul(c, adj(a))), (-1, mul(d, adj(b))))
    x, y, z = [mul(x, adj(x)) for x in [s, t, rho]]
    q = add((1, x), (1, y), (1, z))
    temp = mul(s, rho, adj(t))
    j = add((1, temp), (1, adj(temp)))
    g = add((27, one), (-3, q), (1, j))
    eta = add((9, one), (-1, q), (1, j))
    chi = add(
        (1, mul(x, y)),
        (1, mul(y, z)),
        (1, mul(x, z)),
        (-1, mul(x, y, z)),
        (-1, mul(add((1, q), (-9, one)), add((1, q), (-18, one)))),
        (1, mul(add((1, q), (-15, one)), j)),
    )
    r = add((4, mul(g, g, eta)), (-1, mul(chi, chi)))
    box = {
        sum(n[i] * 16**i for i in ORDER): n
        for n in itertools.product(range(-4, 5), repeat=4)
    }
    assert len(box) == 9**4 and set(r) <= box.keys()
    coeff = {box[k]: c for k, c in r.items()}
    assert len(coeff) == 2083 and all(
        coeff[n] == coeff[tuple(-x for x in n)] for n in coeff
    )
    modes = [
        (n, c * (2 if any(n) else 1))
        for n, c in sorted(coeff.items())
        if n >= tuple(-v for v in n)
    ]
    assert len(modes) == 1042 and sum(abs(c) for n, c in modes) == 5038848
    return modes


def dyadic(s):
    m = re.fullmatch(r"(-?)0x([0-9a-f]+)\.([0-9a-f]+)p([+-]?\d+)", s)
    assert m, s
    a = int(m[2] + m[3], 16) * (-1 if m[1] else 1)
    return Q(a) * Q(2) ** (int(m[4]) - 4 * len(m[3]))


fact = [math.factorial(i) for i in range(26)]


def phase(x):
    # Homogenize every coefficient independently to d^25*25! unlike the Horner recurrence.
    a, d = x.numerator, x.denominator
    units = [a**i * d ** (25 - i) * (fact[25] // fact[i]) for i in range(26)]
    re = sum(units[::4]) - sum(units[2::4])
    im = sum(units[1::4]) - sum(units[3::4])
    den = d**25 * fact[25]
    return tuple((2 * F * n + den) // (2 * den) for n in [re, im])


def cmul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def characters(theta, modes):
    powers = []
    for x in theta:
        z = phase(x)
        v = {0: (1, 0)}
        for k in range(1, 5):
            a, b = cmul(v[k - 1], z)
            v[k] = a, b
            v[-k] = a, -b
        powers.append(v)
    # Cache the first and last pair only.
    p1 = {
        (a, b): cmul(powers[0][a], powers[1][b])
        for a in range(-4, 5)
        for b in range(-4, 5)
    }
    p2 = {
        (a, b): cmul(powers[2][a], powers[3][b])
        for a in range(-4, 5)
        for b in range(-4, 5)
    }
    v = []
    for (a, b, c, d), _ in modes:
        rr, ii = cmul(p1[a, b], p2[c, d])
        den = 1 << (34 * sum(abs(x) for x in (a, b, c, d)))
        v.append([(rr * 2 * C + den) // (2 * den), (ii * 2 * C + den) // (2 * den)])
    return v


def root_up(sq, den):
    # ceil(sqrt(sq)*G/den) computed via integer sqrt rounded UP, then integer division rounded UP.
    n = sq << 80
    r = math.isqrt(n)
    return (r + (r * r != n) + den - 1) // den


def contract_gram(moment, gram, k):
    # ||B^T tensor||_F^2 = moment * (BB^T)^(tensor power k) * moment^T.
    # Keep the original row-major order; each axis is referred to by its explicit base-four stride.
    x = moment
    for ax in range(k):
        s = 4**ax
        y = x.copy()
        for off in range(0, len(x), 4 * s):
            for i in range(s):
                j = off + i
                v0, v1, v2, v3 = x[j], x[j + s], x[j + 2 * s], x[j + 3 * s]
                for h in ORDER:
                    a, b, c, d = gram[h]
                    y[j + h * s] = a * v0 + b * v1 + c * v2 + d * v3
        x = y
    return sum(a * b for a, b in zip(x, moment, strict=True))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("archive", type=Path)
    ap.add_argument("--limit", type=int)
    cfg = ap.parse_args()
    a = cfg.archive.read_bytes()
    assert hashlib.sha256(a).hexdigest() == PIN
    seeds = json.loads(gzip.decompress(a))["seeds"]
    assert len(seeds) == 2775
    modes = atoms()
    freq = fmpz_mat([list(n) for n, _ in modes])
    axis = [list(itertools.combinations_with_replacement(ORDER, k)) for k in range(5)]
    indexes = [
        [m.index(tuple(sorted(l))) for l in itertools.product(ORDER, repeat=k)]
        for k, m in enumerate(axis)
    ]
    ev = [
        fmpz_mat([[c * math.prod(n[i] for i in t) for n, c in modes] for t in ax])
        for ax in axis
    ]
    weight = sum(abs(c) for n, c in modes)
    deg = max(sum(abs(v) for v in n) for n, c in modes)
    assert Q(2 * 4**26, math.factorial(26)) + Q(1, F) <= Q(3, 2**35)
    assert (1 + Q(3, 2**35)) ** deg - 1 + Q(1, C) <= ERR
    checksum = hashlib.sha256()
    smallest = None
    hi_theta = 0
    for idx, row in enumerate(seeds[: cfg.limit]):
        theta = list(map(dyadic, row["theta0"]))
        hi_theta = max(hi_theta, *map(abs, theta))
        assert len(theta) == 4 and max(map(abs, theta)) <= 4
        r = dyadic(row["r"])
        assert r > 0 and len(row["Mth"]) == 16
        B = [dyadic(t) * r for t in row["Mth"]]
        den = math.lcm(*(t.denominator for t in B))
        fb = [int(q * den) for q in B]
        assert [Q(x, den) for x in fb] == B
        rows = [fb[i : i + 4] for i in range(0, 16, 4)]
        gram = [[sum(x * y for x, y in zip(u, v)) for v in rows] for u in rows]
        cs = characters(theta, modes)
        re = fmpz_mat([[x] for x, _ in cs])
        im = fmpz_mat([[x] for _, x in cs])
        center = int((ev[0] * re)[0, 0])
        terms = []
        for k in range(1, 5):
            # Signs -,-,+,+ do not enter the squared norm (k>0).
            vals = list(map(int, (ev[k] * (im if k % 2 else re)).entries()))
            t = [vals[j] for j in indexes[k]]
            terms.append(root_up(contract_gram(t, gram, k), C * den**k * fact[k]))
        dr = iter(map(int, (freq * fmpz_mat(rows)).entries()))
        tail = 0
        for n, c in modes:
            u, v, w, x = (next(dr) for _ in ORDER)
            radius = root_up(u * u + v * v + w * w + x * x, den)
            tail += abs(c) * radius**5
        lo = (
            Q(center, C)
            - Q(sum(terms), G)
            - (1 + ERR) * Q(tail, 120 * G**5)
            - weight * ERR
        )
        assert lo > Q(1, 2), (idx, lo)
        if smallest is None or lo < smallest[0]:
            smallest = (lo, idx)
        line = (
            json.dumps([idx, center, terms, tail], separators=(",", ":")).encode()
            + b"\n"
        )
        checksum.update(line)
        if (idx + 1) % 500 == 0:
            print("checked", idx + 1, flush=True)
    if (
        idx + 1 == 2775
        and checksum.hexdigest()
        != "ea9cd6fc24f40187d2deeedbf07d59ce4b56002e48d3165247c980c26ae1b96e"
    ):
        raise ValueError(
            "independent endpoint digest differs from the original fourth-order computation"
        )
    print(
        json.dumps(
            dict(
                count=idx + 1,
                modes=len(modes),
                weight=weight,
                degree=deg,
                max_center_angle=str(hi_theta),
                minimum_seed=smallest[1],
                minimum_lower=str(smallest[0]),
                bounds_sha256=checksum.hexdigest(),
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
