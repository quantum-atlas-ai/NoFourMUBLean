"""Independently check captured sharp normal tensor packet by exact dyadic interval arithmetic.

This checks projection arithmetic and scalar replay, not the real physical tensor
binding or the enclosure of its true spectral norm.
"""
import argparse
import gzip
import itertools
import json
from fractions import Fraction
from pathlib import Path


def value(pair):
    a, e = pair
    return Fraction(a) * Fraction(2) ** e


def interval(pair):
    lo, hi = map(value, pair)
    assert lo <= hi
    return lo, hi


def integer_matrix(matrix):
    exp = min(e for row in matrix for bounds in row for _, e in bounds)
    decoded = [[tuple(a << (e - exp) for a, e in bounds) for bounds in row]
               for row in matrix]
    assert all(lo <= hi for row in decoded for lo, hi in row)
    return decoded, exp


def overlaps(a, ae, b, be):
    exp = min(ae, be)
    lo, hi = (x << (ae - exp) for x in a)
    s, t = (x << (be - exp) for x in b)
    return max(lo, s) <= min(hi, t)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    products = tuple(x*y for x in a for y in b)
    return min(products), max(products)


def cproduct(a, b):
    return add(mul(a[0], b[0]), neg(mul(a[1], b[1]))), add(mul(a[0], b[1]), mul(a[1], b[0]))


def check_raw(packet):
    """Recover the rows from H, U, H2, X with the original lexicographic pairs.

    The rows and all raw derivative slots are recomputed independently of
    wholeball.py/Arb. Overlap checks are consistency checks, not containment.
    """
    source = packet["source_matrices"]
    raw_h, he = integer_matrix([row for hrow in source["H"] for row in hrow])
    assert len(raw_h) == 36 and all(len(x) == 2 for x in raw_h)
    z, ze = integer_matrix(source["center_products"])
    pairs = list(itertools.combinations(range(6), 2))
    for p, (i, j) in enumerate(pairs):
        for k in range(6):
            b = raw_h[6*j+k]
            re, im = cproduct(raw_h[6*i+k], (b[0], neg(b[1])))
            assert overlaps(re, 2*he, z[6*p+k][0], ze)
            assert overlaps(im, 2*he, z[6*p+k][1], ze)
    ds = {}
    for key, width in (("U", 4), ("H2", 16), ("X", 21)):
        m, exponent = integer_matrix(source[key])
        assert len(m) == 36 and all(len(r) == width for r in m)
        ds[key] = ([[add(x, neg(y)) for x, y in zip(m[6*i+k],m[6*j+k])]
                    for i,j in pairs for k in range(6)], exponent)
    s, se = ds["U"]
    t, te = ds["H2"]
    x, xe = ds["X"]
    counts = {"center_products": 90}
    for key, width, a, ae, b, be in (
            ("c", 84, s, se, x, xe), ("d", 441, x, xe, x, xe)):
        raw, re = integer_matrix(packet["raw"][key])
        assert len(raw) == 30 and all(len(r) == width for r in raw)
        for p in range(15):
            for i,j in itertools.product(range(len(a[0])),range(len(b[0]))):
                col = i*len(b[0])+j
                acc = [(0,0),(0,0)]
                for k in range(6):
                    r = 6*p+k
                    ab = neg(mul(a[r][i],b[r][j]))
                    for part in range(2):
                        acc[part] = add(acc[part],mul(z[r][part],ab))
                for part in range(2):
                    assert overlaps(acc[part],ze+ae+be,raw[p+15*part][col],re), (key,p,col,part)
        counts[key] = 30*width
    raw, re = integer_matrix(packet["raw"]["a2"])
    assert len(raw) == 30 and all(len(r) == 336 for r in raw)
    ex = min(te,2*se)
    scale = lambda a, e: tuple(v << (e-ex) for v in a)
    for p in range(15):
        for i,j,k in itertools.product(range(4),range(4),range(21)):
            col = (4*i+j)*21+k
            acc = [(0,0),(0,0)]
            for l in range(6):
                r = 6*p+l
                a = (neg(mul(scale(t[r][4*i+j],te),x[r][k])),
                     neg(mul(scale(mul(s[r][i],s[r][j]),2*se),x[r][k])))
                for part,result in enumerate(cproduct(z[r],a)):
                    acc[part] = add(acc[part],result)
            for part in range(2):
                assert overlaps(acc[part],ze+ex+xe,raw[p+15*part][col],re), ("a2",p,col,part)
    counts["a2"] = 30*336
    return counts


def check(packet):
    w, we = integer_matrix(packet["source_matrices"]["W"])
    assert len(w) == 21 and all(len(row) == 30 for row in w)
    counts = {}
    for key, width in (("c", 84), ("d", 441), ("a2", 336)):
        raw, re = integer_matrix(packet["raw"][key])
        proj, pe = integer_matrix(packet["projected"][key])
        assert len(raw) == 30 and all(len(row) == width for row in raw)
        assert len(proj) == 21 and all(len(row) == width for row in proj)
        cols = list(zip(*raw))
        count = 0
        for i, wrow in enumerate(w):
            for j, col in enumerate(cols):
                lo = hi = 0
                for (a, b), (c, d) in zip(wrow, col):
                    products = (a*c, a*d, b*c, b*d)
                    lo += min(products)
                    hi += max(products)
                assert overlaps((lo, hi), we + re, proj[i][j], pe), (key, i, j)
                count += 1
        counts[key] = count
    for key in ("c", "d", "a2", "L3a"):
        assert packet["spectral"]["recomputed_" + key] == packet["spectral"]["original_" + key]
    terms = packet["L3a_terms"]
    assert [t["row"] for t in terms] == list(range(90))
    intervals = [interval(t["term"]) for t in terms]
    lo = sum(a for a, _ in intervals)
    hi = sum(b for _, b in intervals)
    s, t = interval(packet["spectral"]["original_L3a"])
    assert max(lo, s) <= min(hi, t)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    args = parser.parse_args()
    with gzip.open(args.packet, "rt") as reader:
        packet = json.load(reader)
    print(json.dumps({"raw":check_raw(packet),"projected":check(packet)}, sort_keys=True))
