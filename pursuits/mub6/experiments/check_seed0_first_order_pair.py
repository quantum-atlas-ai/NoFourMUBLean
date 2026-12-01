"""Verify a two-clique witness for the first-order centre tests on seed 0."""

from fractions import Fraction
import gzip
import hashlib
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[3]
SEED = ROOT / "pursuits/mub6/notes/seed0-stagec-geometry.json.gz"
TABLE = ROOT / "QatlibOpenQuestions/OpenQuestions/MUB6/TaoIntegerPhaseData.lean"
A = (13, 104, 217, 382, 387, 627)
B = (122, 142, 330, 505, 512, 719)
SCALE = 10**8


def pinned(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"unexpected source for {path.name}")
    return raw


def inputs():
    seed = json.loads(gzip.decompress(pinned(SEED, "32c299471d913e8acee3c56cea4bfc4c093443a1de3d83e53cba3c9abf7d2072")))
    text = pinned(TABLE, "822f089544ef6192791441f20c55eea905e1e3aea860d2ed29943cf8f3556ea1").decode()
    prefix = text.split("def integerTable (k :", 1)[0]
    table = [(int(x), int(y)) for x, y in re.findall(r"\((-?\d+), (-?\d+)\)", prefix)]
    if len(table) != 576:
        raise ValueError("unexpected phase table")
    return seed, table


def main():
    seed, table = inputs()
    if len(set(A+B)) != 12:
        raise ValueError("unexpected witness")
    labels = seed["labels"]
    example = (ROOT / "QatlibOpenQuestions/OpenQuestions/MUB6/Seed0SupportEdge.lean").read_text().splitlines()
    a, b = labels[13], labels[330]
    if (a[1:3] != b[1:3] or
            not {f"def first : ℕ := {a[0]}", f"def second : ℕ := {b[0]}",
                 f"def radius : ℚ := {a[1]} / {a[2]}"}.issubset(example) or
            int(seed["U_hex"][13], 16) >> 330 & 1):
        raise ValueError("the physical consumer differs from the released centres, radii or removed edge")
    rootsix = isqrt(6*SCALE*SCALE)
    pi_lower = Fraction(314159265358979323846, 10**20)
    kappa_lower = 2 * pi_lower * Fraction(rootsix, SCALE)
    orth_pairs = [*combinations(A, 2), *combinations(B, 2)]
    for relation, pairs in [("O", orth_pairs), ("U", list(product(A, B)))]:
        source = [int(mask, 16) for mask in seed[relation+"_hex"]]
        margins = []
        for a, b in pairs:
            u, s, t, _ = labels[a]
            v, n, d, _ = labels[b]
            radius = Fraction(s, t) + Fraction(n, d)
            # The common first coordinate is exact. Each of the remaining five
            # order-576 phases is within 2/SCALE of its kernel-certified table entry.
            indices = [3*((v//192**i % 192) - (u//192**i % 192)) % 576 for i in range(5)]
            x = SCALE + sum(table[k][0] for k in indices)
            y = sum(table[k][1] for k in indices)
            floor = isqrt(x*x+y*y)
            lower, upper = floor-10, floor+11
            rho = kappa_lower*radius*SCALE
            margin = rho-upper if relation == "O" else min(lower-(rootsix+1)+rho, rootsix+rho-upper)
            if margin <= 0:
                raise ValueError(f"first-order test could exclude {relation} {a} {b}")
            margins.append((margin/SCALE, a, b))
        minimum, a, b = min(margins)
        removed = sum(not ((source[a] >> b) & 1) for a, b in pairs)
        print(f"{relation}: {len(pairs)} pairs, minimum slack > "
              f"{(minimum*10**6).__floor__()}/10^6 at ({a},{b}), {removed} absent from the source graph")


if __name__ == "__main__":
    main()
