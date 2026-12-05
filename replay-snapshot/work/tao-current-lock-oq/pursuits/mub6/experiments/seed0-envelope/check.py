"""Replay the first seed's envelope using the fixed PR #1766 source snapshot."""

import argparse
from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from math import factorial
from pathlib import Path
import sys


SOURCE = "fe84a3b70425fbcff5e52293945d2446823a1e54"
INPUTS = {
    "seed0-forced-completion-points.json": "2dc9a701f8738321acc4cbff02d5098314860a7c0781192b4d3228d3b55a21e7",
    "seed0-normal-tangent-proposals.json.gz": "eab010d5a006c0df3d51d0846e08d0e5df8db4c95644828e5eef16f8d57c5e1a",
    "seed0-canonical-left-proposal.json.gz": "df4273c37b431c9a595bf9b04d45a733f92e36d2d67517d54ff88db86e7b0e48",
}


def dephase(p, i, j):
    return p[i][j] - p[i][0] - p[0][j] + p[0][0]


def horizontal(p, i, j):
    return p[i][j] - sum(p[i]) / 6 - sum(row[j] for row in p) / 6 + sum(map(sum, p)) / 36


def trig_interval(a, imag):
    """Taylor polynomial of degree 40 and its real Lagrange remainder."""
    start = int(imag)
    value = sum((-1)**k * a**(2*k + start) / factorial(2*k + start)
                for k in range((40 - start)//2 + 1))
    error = abs(a)**41 / factorial(41)
    # Round outward before squaring and summing the endpoint errors.
    scale = 2**48
    return F((value - error) * scale // 1, scale), -F((-value - error) * scale // 1, scale)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def center_gap(p, h):
    """Check the chordal intervals and the horizontal phase-branch error."""
    rho = F(1, 2**18)
    chord_squared = F(0)
    max_chord_squared = F(0)
    for i in range(6):
        for j in range(6):
            a = dephase(p, i, j)
            squared = F(0)
            for imag, center in enumerate(h[i][j]):
                lo, hi = trig_interval(a, imag)
                worst = max(abs(center - lo), abs(center - hi)) + rho
                squared += worst**2
            chord_squared += squared
            max_chord_squared = max(max_chord_squared, squared)
    # If |u-1| ≤ 1/1000, then |arg u| ≤ (1000/999)|u-1| by arctan.
    arg_factor = F(1000, 999)
    require(max_chord_squared <= F(1, 1000)**2, "relative argument leaves the positive-real chart")
    lift = F(1, 30500)
    require(arg_factor**2 * chord_squared <= lift**2, "dephased phase-lift bound fails")
    horizontal_error_squared = sum(
        (horizontal(p, i, j) - p[i][j])**2 for i in range(6) for j in range(6)
    )
    roundtrip = F(1, 2**38)
    require(horizontal_error_squared <= roundtrip**2, "stored phase is not sufficiently horizontal")
    gap = F(1, 30000)
    require(lift + roundtrip < gap, "center gauge budget fails")
    return gap, chord_squared, max_chord_squared, horizontal_error_squared


def replay(snapshot, basis):
    sys.path.insert(0, str(snapshot / "pursuits/mub6/experiments"))
    from check_first_canonical_inverse_error import verify as verify_inverse
    from check_first_hessian_error import center_frames, score as quadratic_score
    from check_first_predictor_envelope import score as tensor_score
    from check_first_tangent_error import score as tangent_score
    from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
    from cover_seed_atlas_spheres import load_cert

    notes = snapshot / "pursuits/mub6/notes"
    for name, expected in INPUTS.items():
        require(sha256((notes / name).read_bytes()).hexdigest() == expected, f"unexpected {name}")

    seed = load_cert(ATLAS)["seeds"][0]
    r, budget = (F.from_float(float.fromhex(seed[key])) for key in ("r", "n"))
    require(seed["o"] == 1, "seed zero orientation changed")
    _, _, _, h = center_frames(basis)
    phases = [F.from_float(float.fromhex(value)) for value in seed["P"]]
    p = [phases[6*i:6*i+6] for i in range(6)]
    gap, chords, max_chord, horizontal_error = center_gap(p, h)

    tangent = tangent_score(basis)
    quadratic = quadratic_score(basis)
    candidate = notes / "seed0-canonical-left-proposal.json.gz"
    expected_inverse = json.loads(gzip.decompress(candidate.read_bytes()))
    inverse = verify_inverse(basis, expected_inverse["left_proposal"])
    require(inverse == expected_inverse, "canonical inverse proposal failed fixed-source replay")
    tensor_score(basis)
    normal = F(*tangent["normal_op_bound"])
    linear_residual = F(*tangent["tangent_residual_frobenius_bound"])
    gap_u = F(*tangent["tangent_reference_distance_bound"])
    quadratic_residual = F(*quadratic["quadratic_residual_bound"])
    u = F(*quadratic["tangent_operator_proposal_bound"])
    beta = F(*quadratic["hessian_operator_proposal_bound"])
    werr = F(*inverse["inverse_difference_bound"])
    k2, k3, k4 = F(7, 2), F(5), F(7)
    inv = F(8, 5)
    dz = F(1, 20000)
    uf = F(*quadratic["tangent_frobenius_proposal_bound"])
    xf, hf = F(23, 5), F(11, 5)
    # The matrices and their caps come from the independently replayed tensor checks.
    c = F(2872, 1000) + werr * F(641, 100) + inv * dz * k2 * uf * xf
    t3 = F(4193, 1000) + werr * F(639, 100) + inv * dz * (k3*uf**3 + 3*k2*hf*uf)
    require(c <= F(29, 10) and t3 <= F(43, 10), "mixed or cubic cap fails")
    speed = u + beta * r
    fourth = inv * (k4*speed**4 + 6*k3*speed**2*beta + 3*k2*beta**2)
    require(fourth <= 130, "fourth derivative cap fails")

    # Dyadic r rounded outward to R; the exact released ellipsoid is still the domain.
    R, tau = F(100001, 10**6), F(23, 10000)
    x = 1 + F(1, 10**10)
    require(0 < r <= R and normal <= x, "radius or normal frame leaves the scalar bound")
    radius = u * R + beta * R**2 / 2 + x*tau
    rate = F(29, 10)*R + 6*x*(beta*R**2/2 + x*tau) + 4*x*radius**2
    residual = inv*(linear_residual*R + quadratic_residual*R**2/2) + F(43, 10)*R**3/6 + 130*R**4/24
    envelope = beta*R**2/2 + x*tau + gap + R*gap_u
    require(0 <= rate < 1 and residual + rate*tau < tau, "strict self-map fails")
    require(envelope < budget, "stored phase budget fails")
    return {
        "source_pr_head": SOURCE,
        "seed_index": 0,
        "atlas_sha256": EXPECTED_SHA256,
        "basis_sha256": sha256(basis.read_bytes()).hexdigest(),
        "source_packets_sha256": INPUTS,
        "bounds": {key: [value.numerator, value.denominator] for key, value in {
            "original_radius": r, "budget": budget, "tau": tau, "center_gap": gap,
            "chord_frobenius_squared": chords, "max_chord_squared": max_chord,
            "stored_horizontal_error_squared": horizontal_error,
            "mixed": c, "cubic": t3, "fourth": fourth, "rate": rate, "residual": residual,
            "selfmap_slack": tau - residual - rate*tau,
            "phase_envelope": envelope, "phase_slack": budget - envelope,
        }.items()},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, help="pristine git archive of the fixed PR head")
    parser.add_argument("basis", type=Path, help="fixed upstream wholeball_basis.json")
    args = parser.parse_args()
    print(json.dumps(replay(args.snapshot.resolve(), args.basis), indent=2, sort_keys=True))
