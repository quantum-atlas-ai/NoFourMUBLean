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


def leading_corner_map(transfer):
    """Read the ordered leading corner as a linear map of its four seed phases."""
    rows, cols, operation = (transfer[field] for field in ('rows', 'cols', 'g'))
    if sorted(rows) != [0, 1, 2] or sorted(cols) != [0, 1, 2]:
        raise ValueError("the corner requires phases outside the leading seed")
    if operation not in ('id', 'conj', 'T', 'conjT'):
        raise ValueError("unknown phase transformation")
    sign = -1 if operation in ('conj', 'conjT') else 1
    transposed = operation in ('T', 'conjT')
    phases = [(1, 1), (1, 2), (2, 1), (2, 2)]

    def coeff(i, j, source):
        index = (cols[j], rows[i]) if transposed else (rows[i], cols[j])
        return sign * int(index == source)

    return [
        [coeff(i, j, source) - coeff(i, 0, source) - coeff(0, j, source) + coeff(0, 0, source)
         for source in phases]
        for i, j in phases
    ]


def leading_orientation(orientation, operation):
    """Transport the branch sign under the four allowed matrix operations."""
    return orientation if operation in ('id', 'conjT') else -orientation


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


def read_atlas(certificate):
    if hashlib.sha256(certificate.read_bytes()).hexdigest() != ARCHIVE_SHA:
        raise ValueError("wrong atlas certificate SHA-256")
    with gzip.open(certificate) as stream:
        return json.load(stream)


def audit(certificate, only_first=False):
    raw = read_atlas(certificate)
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


def lean_witness(source, target, cap, result, *, location=(0, 0, 11), namespace="FirstCap",
                 winding=(0, 0, 0, 0), pi=None):
    """Render the first actual cap as rational data and a kernel-verifiable Gram certificate."""
    src, idx, dst = location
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
        f"-- Seed {src}, cap {idx}, target {dst}, {'zero winding' if pi is None else 'fixed pi endpoint'}. Values are exact rationals.",
        f"namespace {namespace}",
    ]
    for name, nrows, ncols, vs in (
            ('sourceFrame',4,4,src_m), ('targetFrame',4,4,dst_m),
            ('targetMap',4,5,k), ('factorRows',5,5,rows)):
        out.extend([f"/-- Fixed rational {name} for transfer {src}:{idx} → {dst}. -/",
                    f"def {name} : Fin {nrows} → Fin {ncols} → ℚ :=\n  {mat(vs)}",""])
    for name, values in [('sourceCenter',src_c),('targetCenter',dst_c),('pivots',weights),
                         ('normal',[*cap['v'],-read_dyadic(cap['h'])])]:
        out.extend([f"/-- Fixed rational {name} for transfer {src}:{idx} → {dst}. -/",
                    f"def {name} : Fin {len(values)} → ℚ := {vec(values)}",""])
    for name,v in [('sourceRadius',src_r),('targetRadius',dst_r),('capMultiplier',multiplier),('sphereMultiplier',lam),('normBound',s)]:
        out.extend([f"/-- The {name} in the checked transfer. -/",f"def {name} : ℚ := {lit(v)}",""])
    if pi is not None:
        out.extend(["/-- Integer winding vector, represented over the rationals. -/",
                    f"def wind : Fin 4 → ℚ := {vec(winding)}", "",
                    "/-- Rational value substituted for pi at this endpoint. -/",
                    f"def phaseEndpoint : ℚ := {lit(pi)}", ""])
    constant = "sourceCenter i - targetCenter i"
    if pi is not None:
        constant += " + 2 * phaseEndpoint * wind i"
    label = "first" if namespace == "FirstCap" else "specified"
    out.extend([f"/-- The exact factorization and positive weights of the {label} real atlas transfer. -/",
                "theorem check : GramCheck targetMap factorRows pivots normal capMultiplier sphereMultiplier normBound := by",
                "  decide +kernel", "",
                "/-- Radius-scaled target coordinates give the source frame and center difference. -/",
                "theorem frame_eq : ∀ i j, targetRadius * (∑ r, targetFrame i r * targetMap r j) =",
                "    if hj : j.val < 4 then sourceRadius * sourceFrame i ⟨j.val, hj⟩",
                f"    else {constant} := by", "  decide +kernel", "",
                f"/-- Every point of the {label} cap has normalized target squared norm strictly below one. -/",
                "theorem maps_inside (z : Fin 5 → ℝ) (hunit : ∑ i, (z i)^2 = 2) (hone : z 4 = 1)",
                "    (hcap : 0 ≤ ∑ i, (normal i : ℝ) * z i) :",
                "    (∑ r, (∑ i, (targetMap r i : ℝ) * z i)^2) < 1 :=",
                "  transfer_of_rat _ _ _ _ _ _ _ check z hunit hone hcap","",
                f"end {namespace}"])
    return "\n".join(out) + "\n"


def lean_module(raw, src, idx, *, linear_t1=False):
    """Emit the real endpoint certificate for a T0 or leading-corner T1 cap."""
    library = "QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer"
    if not 0 <= src < len(raw['seeds']):
        raise ValueError("source seed out of range")
    seed = raw['seeds'][src]
    if not 0 <= idx < len(seed['caps']['caps']):
        raise ValueError("source cap out of range")
    cap = seed['caps']['caps'][idx]
    edge = seed['transfers'][cap['group_index']]
    kind = 'T1' if linear_t1 else 'T0'
    if edge['kind'] != kind:
        raise ValueError(f"source cap does not have a {kind} transfer")
    dst, wind = edge['target'], edge['wind']
    source, target = read_seed(seed), read_seed(raw['seeds'][dst])
    if linear_t1:
        original_center, original_frame, radius, orientation = source
        corner = leading_corner_map(edge)
        center = [row[0] for row in matmul(corner, [[value] for value in original_center])]
        source = (center, matmul(corner, original_frame), radius,
                  leading_orientation(orientation, edge['g']))
    target_inv = inverse(target[1])
    parts = ["module", "", f"public import {library}"]
    if any(wind):
        parts.append("public import Mathlib.Analysis.Real.Pi.Bounds")
    scope = f"{library}.Seed{src}Cap{idx}"
    parts.extend(["", "/-!", f"# Atlas {kind} transfer from seed {src}, cap {idx}, to seed {dst}", "",
                  "oq_supports: mub6", "", "Generated from the pinned atlas by atlas_affine_transfers.py.", "-/",
                  "", "public section", "", f"namespace {scope}", "", "open Finset", ""])
    endpoints = [('Lower', PI_RANGE[0]), ('Upper', PI_RANGE[1])] if any(wind) else [('Exact', None)]
    for name, phase in endpoints:
        result = check_one(source, target, target_inv, wind, cap, phase or Q(0))
        parts.append(lean_witness(source, target, cap, result, location=(src, idx, dst),
                                  namespace=name, winding=wind, pi=phase))
    if any(wind):
        parts.extend(["/-- Interpolation parameter for the exact real value of pi. -/",
                      "noncomputable def piWeight : ℝ :=",
                      "  (Real.pi - (Lower.phaseEndpoint : ℝ)) * 10^20", "",
                      "/-- The numerical endpoints and their convex parameter bracket the real winding. -/",
                      "theorem pi_interpolation : (0 ≤ piWeight ∧ piWeight ≤ 1) ∧",
                      "    (1 - piWeight) * (Lower.phaseEndpoint : ℝ) +",
                      "      piWeight * (Upper.phaseEndpoint : ℝ) = Real.pi := by",
                      "  have hl := Real.pi_gt_d20", "  have hu := Real.pi_lt_d20",
                      "  unfold piWeight Lower.phaseEndpoint Upper.phaseEndpoint",
                      "  push_cast", "  constructor",
                      "  · constructor <;> linarith", "  · ring", "",
                      "/-- In the original source chart the interpolated target has exactly the prescribed real winding. -/",
                      "theorem frame_at_pi (i : Fin 4) (j : Fin 5) :",
                      "    (1 - piWeight) *",
                      "        ((Lower.targetRadius * (∑ r, Lower.targetFrame i r * Lower.targetMap r j) : ℚ) : ℝ) +",
                      "      piWeight * ((Upper.targetRadius * (∑ r, Upper.targetFrame i r * Upper.targetMap r j) : ℚ) : ℝ) =",
                      "    if hj : j.val < 4 then ((Lower.sourceRadius * Lower.sourceFrame i ⟨j.val, hj⟩ : ℚ) : ℝ)",
                      "    else ((Lower.sourceCenter i - Lower.targetCenter i : ℚ) : ℝ) + 2 * Real.pi * (Lower.wind i : ℝ) := by",
                      "  rw [Lower.frame_eq, Upper.frame_eq]",
                      "  by_cases hj : j.val < 4",
                      "  · simp only [dite_eq_left hj]",
                      "    change (1 - piWeight) * ((Lower.sourceRadius * Lower.sourceFrame i ⟨j.val, hj⟩ : ℚ) : ℝ) +",
                      "      piWeight * ((Lower.sourceRadius * Lower.sourceFrame i ⟨j.val, hj⟩ : ℚ) : ℝ) = _",
                      "    ring",
                      "  · simp only [dite_eq_right hj, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]",
                      "    change (1 - piWeight) * (((Lower.sourceCenter i - Lower.targetCenter i : ℚ) : ℝ) +",
                      "        2 * (Lower.phaseEndpoint : ℝ) * (Lower.wind i : ℝ)) +",
                      "      piWeight * (((Lower.sourceCenter i - Lower.targetCenter i : ℚ) : ℝ) +",
                      "        2 * (Upper.phaseEndpoint : ℝ) * (Lower.wind i : ℝ)) = _",
                      "    rw [← pi_interpolation.2]",
                      "    ring", "",
                      "/-- At the actual real value of pi every point of this cap lies inside the target ball. -/",
                      "theorem maps_inside_pi (z : Fin 5 → ℝ) (hunit : ∑ i, (z i)^2 = 2) (hone : z 4 = 1)",
                      "    (hcap : 0 ≤ ∑ i, (Lower.normal i : ℝ) * z i) :",
                      "    ∑ r, ((1 - piWeight) * (∑ i, (Lower.targetMap r i : ℝ) * z i) +",
                      "      piWeight * (∑ i, (Upper.targetMap r i : ℝ) * z i))^2 < 1 :=",
                      "  interpolate_inside _ _ pi_interpolation.1.1 pi_interpolation.1.2",
                      "    (Lower.maps_inside z hunit hone hcap) (Upper.maps_inside z hunit hone hcap)", ""])
    if linear_t1:
        endpoint = endpoints[0][0]

        def vec(values):
            values = [Q(value) for value in values]
            return "![" + ", ".join(f"({v.numerator}/{v.denominator})" for v in values) + "]"

        def mat(rows):
            return "![" + ",\n    ".join(vec(row) for row in rows) + "]"

        parts.extend([
            "/-- Original published angles before the corner is redephased. -/",
            f"def originalCenter : Fin 4 → ℚ := {vec(original_center)}", "",
            "/-- Original published parameter frame before the corner is redephased. -/",
            f"def originalFrame : Fin 4 → Fin 4 → ℚ := {mat(original_frame)}", "",
            "/-- The exact rephasing map of the original ordered corner. -/",
            f"def cornerMap : Fin 4 → Fin 4 → ℚ := {mat(corner)}", "",
            "/-- Both affine coefficients are the exact projections of the original chart. -/",
            "theorem corner_coeffs :",
            f"    (∀ i, {endpoint}.sourceCenter i = ∑ k, cornerMap i k * originalCenter k) ∧",
            f"    (∀ i j, {endpoint}.sourceFrame i j = ∑ k, cornerMap i k * originalFrame k j) := by",
            "  decide +kernel", "",
        ])
    parts.append(f"end {scope}")
    return "\n".join(parts)+"\n"


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('certificate', type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--lean-first', help='write the embedded example of seed 0, cap 0', type=Path)
    mode.add_argument('--lean-cap', nargs=2, type=int, metavar=('SEED', 'CAP'),
                      help='emit a standalone Lean module for the indicated zero-based T0 cap')
    mode.add_argument('--lean-seeds', nargs=2, type=int, metavar=('START', 'STOP'),
                      help='emit a module for every T0 cap of seeds in the half-open interval')
    cli.add_argument('--output', type=Path, help='destination file for --lean-cap, directory for --lean-seeds')
    args = cli.parse_args()
    if (args.lean_cap is None and args.lean_seeds is None) != (args.output is None):
        cli.error('specify --output together with --lean-cap or --lean-seeds')
    if args.lean_first is not None:
        args.lean_first.write_text(lean_witness(*audit(args.certificate, only_first=True)))
    elif args.lean_cap is not None:
        args.output.write_text(lean_module(read_atlas(args.certificate), *args.lean_cap))
    elif args.lean_seeds is not None:
        raw = read_atlas(args.certificate)
        start, stop = args.lean_seeds
        if not 0 <= start <= stop <= len(raw['seeds']):
            cli.error('seed interval is outside the atlas')
        args.output.mkdir(parents=True, exist_ok=True)
        count = 0
        for src in range(start, stop):
            seed = raw['seeds'][src]
            for idx, cap in enumerate(seed['caps']['caps']):
                if seed['transfers'][cap['group_index']]['kind'] == 'T0':
                    out = args.output / f'Seed{src}Cap{idx}.lean'
                    out.write_text(lean_module(raw, src, idx))
                    count += 1
        print(f'Emitted {count} T0 modules from seeds [{start}, {stop}).')
    else:
        zero, winding = audit(args.certificate)
        print(f'Exact T0 certificates passed: {zero} zero-winding, {winding} nonzero-winding (both pi endpoints).')
