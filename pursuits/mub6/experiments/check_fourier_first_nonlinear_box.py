"""Enclose the published quadratic corner predictor for seed 2346, cap 1."""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from itertools import product
from pathlib import Path

from atlas_affine_transfers import PI_RANGE, inverse, matmul, read_atlas, read_dyadic, read_seed
from check_fourier_group00_quadratic import RECEIPT, integer_frame
from check_fourier_group00_tangent import MUB6, read_normal_columns

SCALE = 2**32
LIMIT = 15 * SCALE // 16


def interval(exact):
    value = exact * SCALE
    return value.numerator // value.denominator, -(-value.numerator // value.denominator)


def mul(a, b):
    lo, hi = a
    left, right = b
    endpoints = [lo * left, lo * right, hi * left, hi * right]
    return min(endpoints) // SCALE, -(-max(endpoints) // SCALE)


def square(a):
    lo, hi = a
    least = min(lo * lo, hi * hi) if lo * hi > 0 else 0
    return least // SCALE, -(-max(lo * lo, hi * hi) // SCALE)


def data(certificate):
    atlas = read_atlas(certificate)
    source = atlas['seeds'][2346]
    cap = source['caps']['caps'][1]
    transfer = source['transfers'][cap['group_index']]
    target, frame, radius, _ = read_seed(atlas['seeds'][transfer['target']])
    target_inverse = inverse([[radius * a for a in row] for row in frame])
    source_radius = read_seed(source)[2]
    locator = tuple(transfer[key] for key in ('target', 'kind', 'g', 'rows', 'cols', 'wind'))
    if locator != (2711, 'T1', 'id', [2, 1, 0], [5, 1, 4], [-1, -1, -1, 0]):
        raise ValueError("unexpected original cap locator")
    rows = transfer['rows']
    cols = transfer['cols']
    corner = []
    for i, j in product(rows[1:], cols[1:]):
        readout = [0] * 36
        readout[6 * i + j] += 1
        readout[6 * i + cols[0]] -= 1
        readout[6 * rows[0] + j] -= 1
        readout[6 * rows[0] + cols[0]] += 1
        corner.append(readout)
    phase = matmul(target_inverse, corner)
    columns = read_normal_columns(
        MUB6 / 'SeedAtlasFrozenFrameData.lean', MUB6 / 'SeedAtlasFrozenBasisData.lean',
    )
    normal = matmul(phase, [
        [column[i][j] for column in columns] for i, j in product(range(6), repeat=2)
    ])
    base = matmul(phase, [[read_dyadic(v)] for v in source['P']])
    constants = [
        matmul(target_inverse, [[2 * pi * w - a] for a, w in zip(target, transfer['wind'])])
        for pi in PI_RANGE
    ]
    constant = [sorted(row[0] + c[i][0] for c in constants) for i, row in enumerate(base)]
    ds, u = integer_frame(2346, atlas['seeds'])
    tangent = [
        [source_radius * Q(c[i][j], ds) for c in u] for i, j in product(range(6), repeat=2)
    ]
    q = json.loads(RECEIPT.read_bytes())['seeds']['2346']
    h = [
        [source_radius**2 * Q(v, q['quadratic_denominator']) for v in row]
        for row in zip(*q['quadratic_numerators'])
    ]
    linear = matmul(phase, tangent)
    bilinear = matmul(normal, h)
    quad = [
        [a[4 * i + i] / 2 if i == j else (a[4 * i + j] + a[4 * j + i]) / 2
         for i in range(4) for j in range(i, 4)]
        for a in bilinear
    ]
    origin = [[interval(lo)[0], interval(hi)[1]] for lo, hi in constant]
    coefficients = [[interval(t) for t in a + b] for a, b in zip(linear, quad)]
    return origin, coefficients, cap['v'], read_dyadic(cap['h'])


def norm_squared_upper(box, origin, coefficients, squares):
    monomials = box + [
        squares[i] if i == j else mul(box[i], box[j]) for i in range(4) for j in range(i, 4)
    ]
    total = 0
    for start, row in zip(origin, coefficients):
        lo, hi = start
        for a, b in zip(row, monomials):
            left, right = mul(a, b)
            lo += left
            hi += right
        total += square((lo, hi))[1]
        if total * SCALE > LIMIT**2:
            return False
    return True


def run_search(certificate):
    origin, coeff, normal, height = data(certificate)
    hn, hd = height.numerator, height.denominator
    stack = [([(-SCALE, SCALE)] * 4, 0)]
    # Preorder instructions, with leaf reason 0 for sphere, 1 for cap, 2 for norm
    # and branch instruction 3+i for bisection in dimension i.
    tree = bytearray()
    depths = [0, 0, 0]
    while stack:
        box, depth = stack.pop()
        squares = [square(a) for a in box]
        if sum(a[0] for a in squares) > SCALE or sum(a[1] for a in squares) < SCALE:
            reason = 0
        elif sum(max(v * lo, v * hi) for v, (lo, hi) in zip(normal, box)) * hd < hn * SCALE:
            reason = 1
        elif norm_squared_upper(box, origin, coeff, squares):
            reason = 2
        else:
            if depth >= 38:
                raise RuntimeError((depth, box, len(tree)))
            i = max(range(4), key=lambda j: box[j][1] - box[j][0])
            a, b = box[i]
            mid = (a + b) // 2
            left, right = box.copy(), box.copy()
            left[i] = a, mid
            right[i] = mid, b
            stack.extend([(right, depth + 1), (left, depth + 1)])
            tree.append(3 + i)
            continue
        tree.append(reason)
        depths[reason] = max(depths[reason], depth)
    receipt = {
        'source': 2346, 'cap': 1, 'target': 2711, 'scale': SCALE, 'norm_limit': str(Q(LIMIT, SCALE)),
        'origin': origin, 'coefficients': coeff, 'normal': normal, 'height': str(height),
        'reason_counts': [tree.count(i) for i in range(3)], 'max_depths': depths,
        'length': len(tree), 'tree_sha256': sha256(tree).hexdigest(),
    }
    return tree, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, help="the published seed_atlas_certificate.json.gz")
    parser.add_argument("--tree", type=Path, help="save the preorder interval checks as bytes")
    args = parser.parse_args()
    tree, receipt = run_search(args.certificate)
    if args.tree is not None:
        args.tree.write_bytes(tree)
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
