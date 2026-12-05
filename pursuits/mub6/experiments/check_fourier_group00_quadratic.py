"""Check a dyadic quadratic predictor on each original Group00 parameter ball.

The coefficients bound the direct row-difference expansion at any Hadamard center
inside the certified complex rectangle. The phase continuation also uses the
certified horizontal distance from the center lift to the published phase array.
"""

import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import isqrt, lcm
from pathlib import Path
import re

import check_fourier_group00_tangent as released
PROJECTION_SCALE = 2**16
WEIGHT_SCALE = 2**88
QUADRATIC_SCALE = 2**32
CENTER_SCALE = 2**44
PAIRS = tuple((i, j) for i in range(6) for j in range(i + 1, 6))
RECEIPT = released.PURSUIT / "notes/fourier-group00-quadratic-replay.json"


def scaled_columns(columns):
    scale = lcm(*(x.denominator for column in columns for row in column for x in row))
    return scale, [[[int(x * scale) for x in row] for row in column] for column in columns]


def integer_frame(index, atlas):
    source = atlas[index]
    stored = released.dyadic_rows(source["U"], 36, 4)
    corners = released.dyadic_rows(source["Mth"], 4, 4)
    adjustments = [released.adjust_tangent(stored, corners, k) for k in range(4)]
    assert sum(err for _, err in adjustments) <= Q(1, 2**60)
    return scaled_columns([col for col, _ in adjustments])


def integer_weight(index, center=None):
    if center is None:
        center = released.read_centers(released.JOINT / "PilotBox" / f"Seed{index}.lean")
    assert len(center) == 6 and all(len(row) == 6 for row in center)
    grid = [[(a * CENTER_SCALE, b * CENTER_SCALE) for a, b in row] for row in center]
    assert all(a.denominator == b.denominator == 1 for row in grid for a, b in row)
    mids, widths = [], []
    for imag in (False, True):
        for i, j in PAIRS:
            values, errors = [], []
            for (ar, ai), (br, bi) in zip(grid[i], grid[j], strict=True):
                a, b, c, d = map(int, (ar, ai, br, bi))
                values.append(a * c + b * d if imag else a * d - b * c)
                errors.append(2**18 * (abs(a) + abs(b) + abs(c) + abs(d)) + 2**37)
            mids.append(values)
            widths.append(errors)
    return mids, widths


def exact_divide(value, divisor):
    quotient, remainder = divmod(value, divisor)
    assert remainder == 0
    return quotient


def positive_definite(matrix):
    previous = 1
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        matrix = [[exact_divide(pivot * matrix[i][j] - matrix[i][0] * matrix[0][j], previous)
                   for j in range(1, len(matrix))] for i in range(1, len(matrix))]
        previous = pivot
    return True


def spectral_upper(rows, denominator, scale, known=None):
    gram = [[sum(x * y for x, y in zip(row, col)) * scale**2 for col in rows] for row in rows]

    def accepts(num):
        fixed = (num * denominator)**2
        return positive_definite([[(fixed if i == j else 0) - val for j, val in enumerate(row)]
                                  for i, row in enumerate(gram)])

    if known is not None:
        upper = Q(known) * scale
        assert upper.denominator == 1 and upper >= 0 and accepts(upper.numerator)
        return Q(known)
    bound = max(sum(map(abs, row)) for row in gram)
    lo, hi = 0, isqrt(bound) // denominator + 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if accepts(mid):
            hi = mid
        else:
            lo = mid
    return Q(hi, scale)


def delta_columns(frame):
    return [[[x[i][k] - x[j][k] for k in range(6)] for i, j in PAIRS] for x in frame]


def tensor_derivative(weights, widths, inverse, factors):
    """Enclose a projected multilinear derivative in the tensor basis."""
    order = len(factors)
    mids, radii = [], []
    for columns in product(*factors):
        terms = []
        for j in range(15):
            diffs = [column[j] for column in columns]
            terms.append([product_int(k) for k in zip(*diffs)])
        physical_m, physical_r = [], []
        for p in range(30):
            d = terms[p % 15]
            if order % 2 == 0:
                q, sign = ((p + 15, -1) if p < 15 else (p - 15, 1))
                if order == 4:
                    sign = -sign
            else:
                q, sign = p, (1 if order == 1 else -1)
            physical_m.append(sign * sum(w * x for w, x in zip(weights[q], d)))
            physical_r.append(sum(w * abs(x) for w, x in zip(widths[q], d)))
        mids.append([sum(b * x for b, x in zip(row, physical_m)) for row in inverse])
        radii.append([sum(abs(b) * x for b, x in zip(row, physical_r)) for row in inverse])
    return mids, radii


def product_int(values):
    x = 1
    for v in values:
        x *= v
    return x


def magnitude(mids, radii, scale):
    return up_sqrt(sum((abs(m) + r)**2 for mm, rr in zip(mids, radii)
                       for m, r in zip(mm, rr)), scale)


def interval_operator(mids, radii, scale, known):
    midpoint = spectral_upper(list(zip(*mids)), scale, 2**16, known)
    perturbation = up_sqrt(sum(v*v for col in radii for v in col), scale)
    return midpoint + perturbation, midpoint


def up_sqrt(square, scale, output_scale=2**16):
    n = isqrt((square * output_scale**2) // scale**2) + 1
    return Q(n, output_scale)


def solve_normal(a, a_scale, b, b_scale):
    """Use exact elimination only to propose the dyadic normal Hessian."""
    a_rows, b_rows = zip(*a), zip(*b)
    size = len(a)
    den = lcm(a_scale, b_scale)
    system = [[x * (den // a_scale) for x in ar] + [-x * (den // b_scale) for x in br]
              for ar, br in zip(a_rows, b_rows)]
    previous = 1
    for i in range(size - 1):
        pivot = system[i][i]
        assert pivot > 0
        for j in range(i + 1, size):
            coefficient = system[j][i]
            for k in range(i + 1, len(system[j])):
                system[j][k] = exact_divide(pivot*system[j][k] - coefficient*system[i][k], previous)
            system[j][i] = 0
        previous = pivot
    solution = []
    for k in range(size, len(system[0])):
        column = [Q(0)] * size
        for i in reversed(range(size)):
            remainder = sum(system[i][j] * column[j] for j in range(i + 1, size))
            column[i] = (Q(system[i][k]) - remainder) / system[i][i]
        solution.append([round(value * QUADRATIC_SCALE) for value in column])
    return solution


def apply_normal(x, z):
    return [[[sum(coef * col[i][j] for coef, col in zip(column, x))
              for j in range(6)] for i in range(len(x[0]))] for column in z]


def plus(a, a_scale, b, b_scale):
    da, db = lcm(a_scale, b_scale) // a_scale, lcm(a_scale, b_scale) // b_scale
    return ([[da*x + db*y for x, y in zip(u, v)] for u, v in zip(a, b)], a_scale*da)


def add_cubic(u_q_mid, u_q_rad, u_q_scale, cubic_mid, cubic_rad, cubic_scale):
    def symmetrize(a, i, j, k):
        return [x+y+z for x, y, z in zip(a[16*i+4*j+k], a[16*j+4*i+k], a[16*k+4*i+j])]
    return (plus([symmetrize(u_q_mid, i, j, k) for i,j,k in product(range(4), repeat=3)],
                 u_q_scale, cubic_mid, cubic_scale),
            plus([symmetrize(u_q_rad, i, j, k) for i,j,k in product(range(4), repeat=3)],
                 u_q_scale, cubic_rad, cubic_scale)[0])


def quartic_tensor(q2, u2q, u4):
    pairings = (((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)))
    locations = tuple(combinations(range(4), 2))
    first, second = [], []
    for v in product(range(4), repeat=4):
        sq = [q2[(4*v[i]+v[j])*16+4*v[k]+v[l]] for ((i,j),(k,l)) in pairings]
        first.append([sum(xs) for xs in zip(*sq)])
        mix = []
        for i, j in locations:
            k, l = tuple(z for z in range(4) if z not in (i,j))
            mix.append(u2q[(4*v[k]+v[l])*16+4*v[i]+v[j]])
        second.append([sum(xs) for xs in zip(*mix)])
    return first, second, u4


def add_quartic(q2, u2q, u4, q_scale, mixed_scale, u_scale):
    a, b, c = quartic_tensor(q2, u2q, u4)
    found, den = plus(a, q_scale, b, mixed_scale)
    return plus(found, den, c, u_scale)


def group00_ball(index):
    path = released.JOINT / "Mixed/WholeBallBudgets" / f"Seed{index}.lean"
    text = path.read_text()

    def parse(name):
        match = re.search(rf"^  {name} := \((\d+)/(\d+)\)", text, re.M)
        return Q(*map(int, match.groups()))

    witness = (released.MUB6 / "FourierSeedEnclosures/Group00.lean").read_text().split(
        f"def seed{index} : Witness where\n", 1)[1]
    frame_d, *frame_nums = released.read_numbers(witness.split("  frame := ⟨",1)[1].split("\n  radius :=",1)[0])
    return parse("r"), parse("budget"), Q(frame_nums[-1], frame_d), released.sha(path)


def calc_one(index, row, atlas, x, xd, previous=None, *, center=None, ball=None,
             inverse_bound=16, inverse_defect=Q(1, 2048)):
    ud, adjusted = integer_frame(index, atlas)
    w, e = integer_weight(index, center)
    b = row["left_inverse_numerators"]
    u = delta_columns(adjusted)
    common = WEIGHT_SCALE * PROJECTION_SCALE
    A, _ = tensor_derivative(w, e, b, [x])
    H2, H2err = tensor_derivative(w, e, b, [u, u])
    z = previous["quadratic_numerators"] if previous else solve_normal(A, common*xd, H2, common*ud**2)
    assert len(z) == 16 and all(len(col) == 21 and all(type(value) is int for value in col) for col in z)
    assert all(z[4*i+j] == z[4*j+i] for i in range(4) for j in range(4))
    qd = xd * QUADRATIC_SCALE
    q = apply_normal(x, z)
    R1, R1err = tensor_derivative(w, e, b, [u])
    AQ, AQerr = tensor_derivative(w, e, b, [q])
    AQH2, second_scale = plus(AQ, common*qd, H2, common*ud**2)
    R2err, _ = plus(AQerr, common*qd, H2err, common*ud**2)
    UQ, UQerr = tensor_derivative(w, e, b, [u, q])
    U3, U3err = tensor_derivative(w, e, b, [u, u, u])
    (R3, third_scale), R3err = add_cubic(UQ, UQerr, common*ud*qd, U3, U3err, common*ud**3)
    UX, UXerr = tensor_derivative(w, e, b, [u, x])
    XX, XXerr = tensor_derivative(w, e, b, [x, x])

    Q2, Q2err = tensor_derivative(w, e, b, [q, q])
    U2Q, U2Qerr = tensor_derivative(w, e, b, [u, u, q])
    U4, U4err = tensor_derivative(w, e, b, [u, u, u, u])
    R4, fourth_scale = add_quartic(Q2, U2Q, U4, common*qd**2, common*ud**2*qd, common*ud**4)
    R4err, _ = add_quartic(Q2err, U2Qerr, U4err, common*qd**2, common*ud**2*qd, common*ud**4)
    QX, QXerr = tensor_derivative(w, e, b, [q, x])
    UUX, UUXerr = tensor_derivative(w, e, b, [u, u, x])
    J2, J2scale = plus(QX, common*qd*xd, UUX, common*ud**2*xd)
    J2err, _ = plus(QXerr, common*qd*xd, UUXerr, common*ud**2*xd)

    first = magnitude(R1, R1err, common*ud)
    second = magnitude(AQH2, R2err, second_scale)
    proposed = previous["midpoint_spectral_bounds"] if previous else {}
    upper = {}
    spectral_data = {
        "cubic_residual": (R3, R3err, third_scale),
        "quartic_residual": (R4, R4err, fourth_scale),
        "mixed_derivative": (UX, UXerr, common*ud*xd),
        "normal_derivative": (XX, XXerr, common*xd*xd),
        "quadratic_derivative": (J2, J2err, J2scale),
    }
    for name, args in spectral_data.items():
        upper[name], midpoint = interval_operator(*args, proposed.get(name))
        upper[name + "_midpoint"] = midpoint
    third, fourth, mixed, normal, ja2 = (upper[name] for name in spectral_data)
    z_norm = spectral_upper(list(zip(*z)), QUADRATIC_SCALE, 2**16, proposed.get("quadratic_frame"))
    x_norm = 1 + Q(1, 10**10)
    phase_quad = z_norm * x_norm

    r, budget, frame_norm, source_hash = group00_ball(index) if ball is None else ball
    assert frame_norm + Q(1,2**30) <= 1 + Q(1,10**8)
    u_norm = 1 + Q(1,10**8)
    gap, slope_gap = Q(1, 2**18), Q(1, 2**30)
    tau_max = (budget - gap - r * slope_gap - phase_quad*r**2/2) / x_norm
    tau = Q((tau_max * 2**20).__floor__(), 2**20)
    assert tau > 0
    u_displacement, q_displacement = u_norm * r, phase_quad * r**2
    base = u_displacement + q_displacement/2
    b_norm = inverse_bound
    # Expand the normal derivative at the quadratic predictor to second order
    # in p. The remaining terms use the global third and fourth Gram bounds.
    rate = inverse_defect + mixed*r + ja2*r**2/2
    rate += b_norm*5*x_norm*(u_displacement*q_displacement/2 + q_displacement**2/8)
    rate += b_norm*7*x_norm*base**3/6
    rate += normal*tau + b_norm*5*x_norm**2*base*tau + b_norm*5*x_norm**3*tau**2/2

    # The constant Gram term vanishes at a Hadamard center. Preserve the
    # first two nonzero interval defects and collect pure p terms through degree
    # four before bounding the higher-order cross terms.
    residual = first*r + second*r**2/2 + third*r**3/6 + fourth*r**4/24
    residual += b_norm*5*(u_displacement*q_displacement**2/8 + q_displacement**3/48)
    residual += b_norm*7*(4*u_displacement**3*(q_displacement/2)
        + 6*u_displacement**2*(q_displacement/2)**2 + 4*u_displacement*(q_displacement/2)**3
        + (q_displacement/2)**4)/24
    residual += b_norm*10*base**5/120
    phase_margin = budget - (gap + r * slope_gap + q_displacement/2 + x_norm * tau)
    margin = tau * (1-rate) - residual

    # On a unit parameter ray, the existing fifth-jet formula uses the
    # instantaneous speed U + t Q and the constant acceleration Q.
    speed = u_norm + r * phase_quad
    ray_fifth = b_norm * (70 * speed**3 * phase_quad + 10 * speed**5
                          + 75 * phase_quad**2 * speed)
    ray_residual = first*r + second*r**2/2 + third*r**3/6 + fourth*r**4/24
    ray_residual += ray_fifth * r**5 / 120
    # Taylor expansion of the normal differential along the same ray.
    jacobian_third = b_norm*x_norm*(7*speed**3 + 15*speed*phase_quad)
    ray_rate = inverse_defect + mixed*r + ja2*r**2/2 + jacobian_third*r**3/6
    ray_rate += (normal + b_norm*5*x_norm**2*base)*tau + b_norm*5*x_norm**3*tau**2/2
    ray_margin = tau * (1-ray_rate) - ray_residual
    assert 0 <= ray_rate < 1 and ray_margin > 0, (index, ray_margin)
    assert 0 <= rate < 1 and margin > 0 and phase_margin > 0, (index, margin, phase_margin)
    print(index, "jets", float(first), float(second), float(third), float(fourth), "a2",float(ja2),"quadratic", float(z_norm),
          "rate", float(rate), "tau",float(tau),"margin",float(margin), flush=True)
    return {
        "source_budgets_sha256": source_hash,
        "quadratic_denominator": QUADRATIC_SCALE,
        "quadratic_numerators": z,
        "midpoint_spectral_bounds": {
            **{name: str(upper[name + "_midpoint"]) for name in spectral_data},
            "quadratic_frame": str(z_norm),
        },
        "projected_jet_norm_upper": list(map(str, (first, second, third, fourth))),
        "mixed_and_normal_hessian_upper": list(map(str, (mixed, normal, ja2))),
        "normal_quadratic_norm_upper": str(z_norm),
        "rate_upper": str(rate), "residual_upper": str(residual), "tau": str(tau),
        "projected_self_mapping_margin": str(margin), "phase_margin": str(phase_margin),
        "ray_fifth_derivative_upper": str(ray_fifth),
        "ray_residual_upper": str(ray_residual),
        "ray_jacobian_third_derivative_upper": str(jacobian_third),
        "ray_rate_upper": str(ray_rate),
        "ray_self_mapping_margin": str(ray_margin),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--receipt", type=Path, default=RECEIPT)
    p.add_argument("--generate", action="store_true")
    p.add_argument("--seed", type=int, choices=released.SEEDS)
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    tangent = json.loads(released.RECEIPT.read_bytes())
    assert released.certificate(tangent) == tangent
    atlas = released.read_atlas()
    before = None if args.generate else json.loads(args.receipt.read_bytes())
    frame_path = released.MUB6 / "SeedAtlasFrozenFrameData.lean"
    basis_path = released.MUB6 / "SeedAtlasFrozenBasisData.lean"
    xd, cols = scaled_columns(released.read_normal_columns(frame_path, basis_path))
    x = delta_columns(cols)
    out = {
        "tangent_receipt_sha256": released.sha(released.RECEIPT),
        "source_box_entry_error": "1/67108864",
        "scope": "Rational majorants for the direct row-difference quadratic predictor at each original center",
        "seeds": {},
    }
    selected = (args.seed,) if args.seed else released.SEEDS
    for index in selected:
        key = str(index)
        previous = before["seeds"][key] if before else None
        out["seeds"][key] = calc_one(index, tangent["seeds"][key], atlas, x, xd, previous)
    if before:
        expected = {**before, "seeds": {str(index): before["seeds"][str(index)] for index in selected}}
        assert out == expected, "replayed estimates do not match the receipt"
    else:
        with args.receipt.open("x") as f:
            json.dump(out, f, separators=(",", ":"))
            f.write("\n")


if __name__ == "__main__":
    main()
