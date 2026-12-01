"""Bound the original first seed's projected mixed and cubic tensors and its predictor scalars."""

import argparse
from fractions import Fraction as F
import gzip
import hashlib
import itertools
import json
from pathlib import Path

from check_first_hessian_error import center_frames, encode
from check_first_tangent_error import ROOT, mm
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert


def squared(matrix):
    return sum(v * v for row in matrix for v in row)


def contractions(basis):
    x, u, h2, h = center_frames(basis)
    real, imag = 0, 1
    mixed = [[], []]
    cubic = [[], []]
    radius = F(1, 2**18)
    phase_error = F(1, 20000)
    for i, l in itertools.combinations(range(6), 2):
        m = [[F(0) for _ in range(4 * 21)] for _ in range(2)]
        t = [[F(0) for _ in range(4**3)] for _ in range(2)]
        for k in range(6):
            a, b = h[i][k]
            c, d = h[l][k]
            zr, zi = a * c + b * d, b * c - a * d
            if (
                2 * ((abs(a) + abs(b) + abs(c) + abs(d)) * radius + 2 * radius**2)
                > phase_error
            ):
                raise ValueError("row product leaves the certified complex error")

            def direction(frame):
                return [
                    v - w
                    for v, w in zip(frame[6 * i + k], frame[6 * l + k], strict=True)
                ]

            du, dx, dh = direction(u), direction(x), direction(h2)
            for col, (a, b) in enumerate(itertools.product(range(4), range(21))):
                value = du[a] * dx[b]
                m[real][col] -= zr * value
                m[imag][col] -= zi * value
            for col, (a, b, c) in enumerate(itertools.product(range(4), repeat=3)):
                pr = -(
                    dh[4 * a + b] * du[c]
                    + dh[4 * a + c] * du[b]
                    + dh[4 * b + c] * du[a]
                )
                pi = -du[a] * du[b] * du[c]
                t[real][col] += zr * pr - zi * pi
                t[imag][col] += zr * pi + zi * pr
        for component in (real, imag):
            mixed[component].append(m[component])
            cubic[component].append(t[component])
    return mixed[real] + mixed[imag], cubic[real] + cubic[imag], squared(x), squared(h2)


def score(basis):
    raw = (ROOT / "notes/seed0-canonical-left-proposal.json.gz").read_bytes()
    proposal = json.loads(gzip.decompress(raw))
    if (
        proposal["seed_index"] != 0
        or proposal["source_atlas_sha256"] != EXPECTED_SHA256
    ):
        raise ValueError("unexpected canonical left inverse")
    w = [
        [F(v, proposal["dyadic_denominator"]) for v in row]
        for row in proposal["left_proposal"]
    ]
    c0, t0, xf2, hf2 = contractions(basis)
    cof, cf, tif, tf = F(641, 100), F(2872, 1000), F(639, 100), F(4193, 1000)
    squares = {
        "mixed_raw": squared(c0),
        "mixed_projected": squared(mm(w, c0)),
        "cubic_raw": squared(t0),
        "cubic_projected": squared(mm(w, t0)),
        "normal_frame": xf2,
        "quadratic_proposal": hf2,
    }
    xf, hf = F(23, 5), F(11, 5)
    for (name, n), cap in zip(squares.items(), (cof, cf, tif, tf, xf, hf), strict=True):
        if n > cap**2:
            raise ValueError(f"{name} Frobenius inequality fails")
    werr = F(*proposal["inverse_difference_bound"])
    # Frobenius norms of the directional input matrices. Multilinear perturbations are summed over columns.
    du, dh, dz = F(1, 4000), F(3, 500), F(1, 20000)
    uf = F(2)
    uf1 = uf + du
    k2, k3, k4, k5 = F(7, 2), F(5), F(7), F(10)
    winv = F(8, 5)
    mixed_error = k2 * xf * (du + dz * uf)
    cubic_error = (
        k3 * du * (uf1**2 + uf1 * uf + uf**2)
        + 3 * k2 * (dh * uf1 + hf * du)
        + dz * (k3 * uf**3 + 3 * k2 * hf * uf)
    )
    c = cf + werr * cof + winv * mixed_error
    t3 = tf + werr * tif + winv * cubic_error
    u, x, beta = F(1000251, 10**6), 1 + F(1, 10**10), F(1319, 1000)
    seed = load_cert(ATLAS)["seeds"][0]
    r = F.from_float(float.fromhex(seed["r"]))
    budget = F.from_float(float.fromhex(seed["n"]))
    speed = u + r * beta
    # Each remaining derivative occurs only on decomposable tuples of directions, including repeats.
    derivative = {
        "c": c,
        "d": winv * k2 * x**2,
        "a2": winv * x * (k3 * u**2 + k2 * beta),
        "l3a": winv * x * (k4 * speed**3 + 3 * k3 * beta * speed),
        "t3": t3,
        "t4": winv * (k4 * u**4 + 6 * k3 * beta * u**2 + 3 * k2 * beta**2),
        "l5": winv
        * (k5 * speed**5 + 10 * k4 * beta * speed**3 + 15 * k3 * beta**2 * speed),
    }
    caps = {
        "c": F(3),
        "d": F(6),
        "a2": F(16),
        "l3a": F(55),
        "t3": F(9, 2),
        "t4": F(110),
        "l5": F(500),
    }
    if any(derivative[key] > val for key, val in caps.items()):
        raise ValueError("a predictor derivative exceeds the proposed rational bound")
    tau = F(3, 1250)
    l3 = 8
    q = (
        caps["c"] * r
        + caps["a2"] * r**2 / 2
        + caps["l3a"] * r**3 / 6
        + (caps["d"] + l3 * x**2 * (u * r + beta * r**2 / 2)) * tau
        + l3 * x**3 * tau**2 / 2
    )
    residual = caps["t3"] * r**3 / 6 + caps["t4"] * r**4 / 24 + caps["l5"] * r**5 / 120
    envelope = beta * r * r / 2 + x * tau + F(1, 7500) + r * du
    if not (0 < q < 1 and residual + q * tau < tau and envelope < budget):
        raise ValueError("full-radius strict scalar tests fail")
    return {
        "seed_index": 0,
        "source_atlas_sha256": EXPECTED_SHA256,
        "canonical_left_packet_sha256": hashlib.sha256(raw).hexdigest(),
        "frobenius_squared": {k: encode(v) for k, v in squares.items()},
        "conditional_derivative_bounds": {k: encode(v) for k, v in derivative.items()},
        "rounded_derivative_bounds": {k: encode(v) for k, v in caps.items()},
        "tau": encode(tau),
        "contraction_rate": encode(q),
        "origin_residual": encode(residual),
        "selfmap_slack": encode(tau - residual - q * tau),
        "phase_envelope": encode(envelope),
        "published_budget": encode(budget),
        "phase_slack": encode(budget - envelope),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("basis", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(
        json.dumps(score(args.basis), indent=2, sort_keys=True) + "\n"
    )
