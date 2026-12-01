"""Check all same-corner transfers in the published NoFourMUBS atlas by rational arithmetic.

A certificate has x.x = 1, v.x >= h, and target coordinates K [x; 1].
Choose a nonnegative rational cap multiplier m.  The homogeneous matrix of
s - ||K[x;1]||^2 + lambda (x.x-1) - m (v.x-h) must be positive.
A strict bound s < 1 then places the target point inside the ball.  For winding
transfers the two rational endpoints bounding pi suffice by convexity.
"""
import argparse
from fractions import Fraction as Q
import gzip
import hashlib
import json
from math import isqrt
from pathlib import Path

ARCHIVE_SHA = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
PI_DEN = 10**20
PI_RANGE = (Q(314159265358979323846, PI_DEN), Q(314159265358979323847, PI_DEN))


def read_dyadic(value):
    """Interpret a stored hexadecimal binary64 value exactly."""
    return Q.from_float(float.fromhex(value))


def inverse(rows):
    n = len(rows)
    a = [r.copy() + [Q(i == j) for j in range(n)] for i, r in enumerate(rows)]
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(n):
            if j != i:
                a[j] = [v - a[j][i] * w for v, w in zip(a[j], a[i])]
    return [r[n:] for r in a]


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def ldl(a):
    """Positive LDL^T with exact Schur complements. Fail on a zero pivot."""
    n = len(a)
    c = [r.copy() for r in a]
    lower = [[Q(i == j) for j in range(n)] for i in range(n)]
    pivots = []
    for k in range(n):
        pivot = c[k][k]
        if pivot <= 0:
            raise ValueError(f"nonpositive pivot at {k}")
        pivots.append(pivot)
        for i in range(k+1, n):
            lower[i][k] = c[i][k] / pivot
            for j in range(k+1, i+1):
                c[i][j] -= lower[i][k]*c[j][k]
    return list(zip(*lower)), pivots


def read_seed(raw):
    entries = list(map(read_dyadic, raw['Mth']))
    return (list(map(read_dyadic, raw['theta0'])),
            [entries[i:i+4] for i in range(0,16,4)], read_dyadic(raw['r']), raw['o'])


def check_one(source, target, target_inv, winding, cap, pi):
    cs, ms, rs, source_orientation = source
    ct, _, rt, target_orientation = target
    if source_orientation != target_orientation or rt <= 0 or rs <= 0:
        raise ValueError("incompatible seed")
    v = cap['v']
    if len(v) != 4 or not all(type(x) is int for x in v):
        raise ValueError("non-integral normal")
    h = read_dyadic(cap['h'])
    lam = read_dyadic(cap['lambda_'] if 'lambda_' in cap else cap['lambda'])
    mu = read_dyadic(cap['mu'])
    s = (1 + read_dyadic(cap['s'])) / 2
    multipliers = [read_dyadic(t) if isinstance(t, str) else t
                   for t in cap.get('multiplier_vec', [0, 0, 0, 0])]
    if mu < 0 or not 0 <= s < 1 or len(multipliers) != 4 or any(multipliers):
        raise ValueError("unexpected multiplier or norm bound")
    norm_sq = sum(t*t for t in v)
    if not 0 < h or h*h >= norm_sq:
        raise ValueError("invalid cap")
    # The proof requires only m >= 0, so any nearby rational approximation is safe.
    den = 2**64
    m = mu * den / isqrt(norm_sq * den**2)
    affine = [[rs*t/rt for t in r] + [(cs[i] - ct[i]+2*pi*winding[i])/rt] for i,r in enumerate(ms)]
    k = matmul(target_inv, affine)
    gram = matmul(list(zip(*k)), k)
    a = [r.copy() for r in gram]
    for i in range(5):
        for j in range(5):
            a[i][j] = -gram[i][j]
        a[i][i] += lam if i < 4 else s - lam + m*h
    for i in range(4):
        a[i][4] -= m*v[i]/2
        a[4][i] -= m*v[i]/2
    rows, pivots = ldl(a)
    return k, rows, pivots, m, lam, s


def audit(certificate, only_first=False):
    if hashlib.sha256(certificate.read_bytes()).hexdigest() != ARCHIVE_SHA:
        raise ValueError("wrong atlas certificate SHA-256")
    with gzip.open(certificate) as stream:
        raw = json.load(stream)
    seeds = [read_seed(t) for t in raw['seeds']]
    inverses = {}
    counts = [0, 0]
    for j, seed in enumerate(raw['seeds']):
        for i, cap in enumerate(seed['caps']['caps']):
            edge = seed['transfers'][cap['group_index']]
            if edge['kind'] != 'T0':
                continue
            t = edge['target']
            wind = edge['wind']
            if len(wind) != 4 or any(type(a) is not int for a in wind):
                raise ValueError((j, i, 'invalid winding'))
            if t not in inverses:
                inverses[t] = inverse(seeds[t][1])
            try:
                for pi in PI_RANGE if any(wind) else [Q(0)]:
                    result = check_one(seeds[j], seeds[t], inverses[t], wind, cap, pi)
            except Exception as error:
                raise ValueError((j, i, t)) from error
            counts[bool(any(wind))] += 1
            if only_first:
                if (j, i, t) != (0, 0, 11) or any(wind):
                    raise ValueError("first T0 locator changed")
                return seeds[j], seeds[t], cap, result
    if counts != [13432, 87]:
        raise ValueError(f"unexpected record counts {counts}")
    return counts


def lean_witness(source, target, cap, result):
    """Render the first actual cap as rational data and a kernel-verifiable Gram certificate."""
    src_c, src_m, src_r, _ = source
    dst_c, dst_m, dst_r, _ = target
    k, rows, weights, multiplier, lam, s = result
    def lit(v):
        v = Q(v)
        return str(v.numerator) if v.denominator == 1 else f"({v.numerator}/{v.denominator})"
    def vec(values):
        return "![" + ", ".join(lit(v) for v in values) + "]"
    def mat(rows):
        return "![" + ",\n    ".join(vec(row) for row in rows) + "]"
    out = [
        "-- Generated by pursuits/mub6/experiments/atlas_affine_transfers.py.",
        "-- Seed 0, cap 0, target 11, zero winding. Values are exact rationals.",
        "namespace FirstCap",
    ]
    for name, nrows, ncols, vs in (
            ('sourceFrame',4,4,src_m), ('targetFrame',4,4,dst_m),
            ('targetMap',4,5,k), ('factorRows',5,5,rows)):
        out.extend([f"/-- Fixed rational {name} for transfer 0:0 → 11. -/",
                    f"def {name} : Fin {nrows} → Fin {ncols} → ℚ :=\n  {mat(vs)}",""])
    for name, values in [('sourceCenter',src_c),('targetCenter',dst_c),('pivots',weights),
                         ('normal',[*cap['v'],-read_dyadic(cap['h'])])]:
        out.extend([f"/-- Fixed rational {name} for transfer 0:0 → 11. -/",
                    f"def {name} : Fin {len(values)} → ℚ := {vec(values)}",""])
    for name,v in [('sourceRadius',src_r),('targetRadius',dst_r),('capMultiplier',multiplier),('sphereMultiplier',lam),('normBound',s)]:
        out.extend([f"/-- The {name} in the checked transfer. -/",f"def {name} : ℚ := {lit(v)}",""])
    out.extend(["/-- The exact factorization and positive weights of the first real atlas transfer. -/",
                "theorem check : GramCheck targetMap factorRows pivots normal capMultiplier sphereMultiplier normBound := by",
                "  decide +kernel", "",
                "/-- Radius-scaled target coordinates give the source frame and center difference. -/",
                "theorem frame_eq : ∀ i j, targetRadius * (∑ r, targetFrame i r * targetMap r j) =",
                "    if hj : j.val < 4 then sourceRadius * sourceFrame i ⟨j.val, hj⟩",
                "    else sourceCenter i - targetCenter i := by", "  decide +kernel", "",
                "/-- Every point of the first cap has normalized target squared norm strictly below one. -/",
                "theorem maps_inside (z : Fin 5 → ℝ) (hunit : ∑ i, (z i)^2 = 2) (hone : z 4 = 1)",
                "    (hcap : 0 ≤ ∑ i, (normal i : ℝ) * z i) :",
                "    (∑ r, (∑ i, (targetMap r i : ℝ) * z i)^2) < 1 :=",
                "  transfer_of_rat _ _ _ _ _ _ _ check z hunit hone hcap","",
                "end FirstCap"])
    return "\n".join(out) + "\n"


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('certificate', type=Path)
    cli.add_argument('--lean-first', help='write the Lean source of cap 0 of seed 0', type=Path)
    args = cli.parse_args()
    if args.lean_first is not None:
        args.lean_first.write_text(lean_witness(*audit(args.certificate, only_first=True)))
    else:
        zero, winding = audit(args.certificate)
        print(f'Exact T0 certificates passed: {zero} zero-winding, {winding} nonzero-winding (both pi endpoints).')
