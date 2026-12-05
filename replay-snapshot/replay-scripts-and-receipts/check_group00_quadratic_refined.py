"""Check a dyadic quadratic predictor at the actual four original Group00 boxes."""

import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import isqrt, lcm
from pathlib import Path
import re

import check_fourier_group00_tangent as released
from verify_scaled_group00_tangent_arithmetic import integer_frame, integer_weight, PAIRS
from probe_group00_spectral_linear_predictor import spectral_upper

PROJECTION_SCALE = 2**16
WEIGHT_SCALE = 2**88
QUADRATIC_SCALE = 2**32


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


def interval_operator(mids, radii, scale):
    return spectral_upper(list(zip(*mids)), scale, 2**16) + up_sqrt(
        sum(v*v for col in radii for v in col), scale)


def up_sqrt(square, scale, output_scale=2**16):
    n = isqrt((square * output_scale**2) // scale**2) + 1
    return Q(n, output_scale)


def solve_normal(a, a_scale, b, b_scale):
    """Use exact elimination only to propose the dyadic normal Hessian."""
    a_rows, b_rows = zip(*a), zip(*b)
    size = len(a)
    system = [[Q(x, a_scale) for x in ar] + [-Q(x, b_scale) for x in br]
              for ar, br in zip(a_rows, b_rows)]
    for i in range(size):
        pivot = system[i][i]
        assert pivot > 0
        system[i] = [x / pivot for x in system[i]]
        for j in range(size):
            if i != j:
                weight = system[j][i]
                system[j] = [x - weight*y for x, y in zip(system[j], system[i])]
    return [list(col) for col in zip(*[[round(x * QUADRATIC_SCALE)
                                        for x in row[size:]] for row in system])]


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


def calc_one(index, row, atlas, x, xd, previous=None):
    ud, adjusted, adjustment = integer_frame(index, atlas)
    w, e = integer_weight(index)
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
    third = interval_operator(R3, R3err, third_scale)
    fourth = interval_operator(R4, R4err, fourth_scale)
    mixed = interval_operator(UX, UXerr, common*ud*xd)
    normal = interval_operator(XX, XXerr, common*xd*xd)
    ja2 = interval_operator(J2, J2err, J2scale)
    z_norm = spectral_upper(list(zip(*z)), QUADRATIC_SCALE, 2**16)
    x_norm = 1 + Q(1, 10**10)
    phase_quad = z_norm * x_norm

    path = released.JOINT / "Mixed/WholeBallBudgets" / f"Seed{index}.lean"
    text = path.read_text()
    def parse(k):
        return Q(*map(int, re.search(rf"^  {k} := \((\d+)/(\d+)\)", text, re.M).groups()))
    r, budget = parse("r"), parse("budget")
    witness = (released.MUB6 / "FourierSeedEnclosures/Group00.lean").read_text().split(
        f"def seed{index} : Witness where\n", 1)[1]
    frame_d, *frame_nums = released.read_numbers(witness.split("  frame := ⟨",1)[1].split("\n  radius :=",1)[0])
    assert Q(frame_nums[-1],frame_d) + Q(1,2**30) <= 1 + Q(1,10**8)
    assert adjustment * 2**60 <= ud**2
    u_norm = 1 + Q(1,10**8)
    gap, slope_gap = Q(1, 2**18), Q(1, 2**30)
    tau_max = (budget - gap - r * slope_gap - phase_quad*r**2/2) / x_norm
    tau = Q((tau_max * 2**20).__floor__(), 2**20)
    assert tau > 0
    u_displacement, q_displacement = u_norm * r, phase_quad * r**2
    base = u_displacement + q_displacement/2
    b_norm = 16
    rate = Q(1,2048) + mixed*r + ja2*r**2/2
    rate += b_norm*5*x_norm*(u_displacement*q_displacement/2 + q_displacement**2/8)
    rate += b_norm*7*x_norm*base**3/6
    rate += normal*tau + b_norm*5*x_norm**2*base*tau + b_norm*5*x_norm**3*tau**2/2

    residual = first*r + second*r**2/2 + third*r**3/6 + fourth*r**4/24
    residual += b_norm*5*(u_displacement*q_displacement**2/8 + q_displacement**3/48)
    residual += b_norm*7*(4*u_displacement**3*(q_displacement/2)
        + 6*u_displacement**2*(q_displacement/2)**2 + 4*u_displacement*(q_displacement/2)**3
        + (q_displacement/2)**4)/24
    residual += b_norm*10*base**5/120
    phase_margin = budget - (gap + r * slope_gap + q_displacement/2 + x_norm * tau)
    margin = tau * (1-rate) - residual
    print(index, "jets", float(first), float(second), float(third), float(fourth), "a2",float(ja2),"quadratic", float(z_norm),
          "rate", float(rate), "tau",float(tau),"margin",float(margin), flush=True)
    return {
        "quadratic_denominator": QUADRATIC_SCALE, "quadratic_numerators": z,
        "projected_jet_norm_upper": list(map(str, (first, second, third, fourth))),
        "mixed_and_normal_hessian_upper": list(map(str, (mixed, normal, ja2))),
        "normal_quadratic_norm_upper": str(z_norm),
        "rate_upper": str(rate), "residual_upper": str(residual), "tau": str(tau),
        "projected_self_mapping_margin": str(margin), "phase_margin": str(phase_margin),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", type=Path)
    p.add_argument("--replay", type=Path)
    p.add_argument("--seed", type=int)
    args = p.parse_args()
    receipt = json.loads(released.RECEIPT.read_bytes())
    atlas = released.read_atlas()
    before = json.loads(args.replay.read_bytes()) if args.replay else None
    frame_path = released.MUB6 / "SeedAtlasFrozenFrameData.lean"
    basis_path = released.MUB6 / "SeedAtlasFrozenBasisData.lean"
    xd = 36 * int(re.search(r"^def denominator : ℤ := (\d+)$", basis_path.read_text(), re.M)[1])
    x = delta_columns([[[int(xd * v) for v in row] for row in col]
                       for col in released.read_normal_columns(frame_path, basis_path)])
    out = {}
    for key, row in receipt["seeds"].items():
        if args.seed is None or int(key) == args.seed:
            out[key] = calc_one(int(key), row, atlas, x, xd, before[key] if before else None)
    if before:
        assert out == {key: before[key] for key in out}
    if args.write:
        with args.write.open("x") as f:
            json.dump(out, f, separators=(",", ":"))
            f.write("\n")


if __name__ == "__main__":
    main()
