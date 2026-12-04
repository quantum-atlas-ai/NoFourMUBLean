"""Enclose the difference between the exact quadratic and released affine predictors on cap 2346:1."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from check_fourier_first_nonlinear_box import SCALE, data, interval, mul, square

RESIDUAL_BOUND = Fraction(3, 50)
WEIGHTED_BOUND = Fraction(21450745506647, 375000000000000)
CENTER_BOUND = Fraction(1913, 480000)


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def coefficients(certificate, replay):
    plan = json.loads(replay.read_bytes())
    record, = (entry for entry in plan['records'] if entry['cap'] == 1)
    if (plan['seed'], record['kind'], record['target']) != (2346, 'T1', 2711):
        raise ValueError('Unexpected source cap or transfer target')
    gram = record['rational_grams']['target']
    offset, coeff, normal, height = data(certificate)
    if normal != gram['normal'] or height != Fraction(gram['cap_height']):
        raise ValueError('The rational Gram witness describes a different cap')

    affine = [[Fraction(value) for value in row] for row in gram['predictor']]
    residual_offset = [
        subtract(value, interval(row[4]))
        for value, row in zip(offset, affine, strict=True)
    ]
    residual_coeff = []
    for quadratic_row, affine_row in zip(coeff, affine, strict=True):
        linear = [
            subtract(value, interval(reference))
            for value, reference in zip(quadratic_row[:4], affine_row[:4], strict=True)
        ]
        residual_coeff.append(linear + quadratic_row[4:])
    return residual_offset, residual_coeff, normal, height, Fraction(gram['budget'])


def residual_pass(box, squares, offset, coeff):
    monomials = box + [
        squares[i] if i == j else mul(box[i], box[j])
        for i in range(4) for j in range(i, 4)
    ]
    total = 0
    for constant, terms in zip(offset, coeff, strict=True):
        lo, hi = constant
        for term, value in zip(terms, monomials, strict=True):
            lower, upper = mul(term, value)
            lo += lower
            hi += upper
        total += square((lo, hi))[1]
        if total * RESIDUAL_BOUND.denominator**2 > RESIDUAL_BOUND.numerator**2 * SCALE:
            return False
    return True


def run_search(certificate, replay):
    offset, coeff, normal, height, gram_budget = coefficients(certificate, replay)
    margin = gram_budget - (RESIDUAL_BOUND + WEIGHTED_BOUND + CENTER_BOUND)
    if margin <= 0:
        raise ValueError('The proposed residual bound does not fit the released Gram budget')

    stack = [([(-SCALE, SCALE)] * 4, 0)]
    depths = [0, 0, 0]
    tree = bytearray()
    while stack:
        box, depth = stack.pop()
        squares = [square(side) for side in box]
        if sum(side[0] for side in squares) > SCALE or sum(side[1] for side in squares) < SCALE:
            reason = 0
        elif sum(max(v * lo, v * hi) for v, (lo, hi) in zip(normal, box, strict=True)) * height.denominator < height.numerator * SCALE:
            reason = 1
        elif residual_pass(box, squares, offset, coeff):
            reason = 2
        else:
            if depth >= 40:
                raise RuntimeError(f'Unclosed cap residual box {box}')
            axis = max(range(4), key=lambda j: box[j][1] - box[j][0])
            lo, hi = box[axis]
            mid = (lo + hi) // 2
            left, right = box.copy(), box.copy()
            left[axis], right[axis] = (lo, mid), (mid, hi)
            stack.extend([(right, depth + 1), (left, depth + 1)])
            tree.append(3 + axis)
            continue
        tree.append(reason)
        depths[reason] = max(depths[reason], depth)

    receipt = {
        'source': 2346, 'cap': 1, 'target': 2711, 'scale': SCALE,
        'norm_limit': str(RESIDUAL_BOUND), 'norm_limit_squared': str(RESIDUAL_BOUND**2),
        'original_gram_budget': str(gram_budget), 'remaining_after_all_errors': str(margin),
        'origin': offset, 'coefficients': coeff, 'normal': normal, 'height': str(height),
        'reason_counts': [tree.count(i) for i in range(3)], 'max_depths': depths,
        'length': len(tree), 'tree_sha256': sha256(tree).hexdigest(),
        'original_corner_replay_sha256': sha256(replay.read_bytes()).hexdigest(),
        'atlas_sha256': sha256(certificate.read_bytes()).hexdigest(),
        'weighted_normal_bound': str(WEIGHTED_BOUND), 'center_bound': str(CENTER_BOUND),
    }
    return bytes(tree), receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, help='original compressed phase atlas')
    parser.add_argument('gram_replay', type=Path, help='Seed2346.json from replay_group00_corner_bounds.py')
    parser.add_argument('--tree', type=Path, help='optional output for the closed-box subdivision')
    args = parser.parse_args()
    tree, receipt = run_search(args.certificate, args.gram_replay)
    if args.tree is not None:
        args.tree.write_bytes(tree)
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
