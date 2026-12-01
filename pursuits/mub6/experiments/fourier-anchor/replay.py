"""Extract the two Fourier-centre checks from the specified NoFourMUBS revision."""

import argparse
from fractions import Fraction
import gzip
import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys

COMMIT = "827b48379bf52fc0272654afe54f682f7eb77036"
CERTIFICATE = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
ROOTS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fraction(value):
    return Fraction.from_float(float(value))


def integer(value):
    result = value.unique_fmpz()
    if result is None or value != int(result):
        raise ValueError("expected an exact integer coefficient")
    return int(result)


def verify(root):
    if subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip() != COMMIT:
        raise ValueError("unexpected source commit")
    if subprocess.run(["git", "-C", root, "diff", "--quiet", COMMIT, "--", "proof/seed_atlas", "proof/atlas"]).returncode:
        raise ValueError("upstream certificate or checker was modified")
    src = root / "proof/seed_atlas"
    cert = src / "results/seed_atlas_certificate.json.gz"
    if digest(cert) != CERTIFICATE:
        raise ValueError("unexpected certificate digest")
    sys.path.insert(0, str(src / "cert"))
    import edgecert as ec
    import edge_wholeball as ew
    import numpy as np
    import tmarb as tm

    with gzip.open(cert) as f:
        ed = json.load(f)["edge"][0]
    eb = ec.EdgeBall(ed)
    if eb.k != [16]*4 or any(eb.q0):
        raise ValueError("unexpected chart at the origin")
    published = json.loads((src/"results/arb_receipt.json").read_text())["results"]
    edge = next(a for a in published if a["item"] == "edge" and a["index"] == 0)
    fourier = next(a for a in published if a["item"] == "fourier")
    if edge["c1_boxes"] != 0 or not fourier["ok"] or fourier["edge"] != 0:
        raise ValueError("published Fourier anchor did not use the whole-ball branch")
    whole = ec.certify_edge_wholeball(eb, ed, ec.GraphData(ed["graph"]))
    if not whole["ok"] or not whole["f6"]:
        raise ValueError("upstream whole-ball or zero-residual check failed")

    # Group the exact integer Laurent coefficients at q0[i,j] = (ij mod 6) π/3.
    exponents, coefficients, _ = ew.coefficients()
    weights = [[[0, 0] for _ in range(6)] for _ in range(31)]
    for m in range(exponents.nrows()):
        exponent = sum(integer(exponents[m, 6*i+j])*((i*j) % 6)
                       for i in range(6) for j in range(6)) % 6
        for row, c in enumerate(coefficients[m]):
            weight = weights[row][exponent]
            weight[0] += integer(c.real)
            weight[1] += integer(c.imag)
    for row in weights:
        # Twice the real part is rational_part + sqrt_part * sqrt(3).
        rational_part = sum(a*(2*u+v) for (a, _), (u, v) in zip(row, ROOTS))
        sqrt_part = -sum(b*v for (_, b), (_, v) in zip(row, ROOTS))
        if (rational_part, sqrt_part) != (0, 0):
            raise ValueError("nonzero whole-ball origin residual")

    # The 16 adjacent closed boxes all meet w=0. The lexicographically first one
    # is the first origin candidate considered by f6_in_edge.
    idx = [7]*4
    wc = np.array([[eb.r_a*(2*i+1-k)/k for i, k in zip(idx, eb.k)]], dtype=object)
    hw = np.array([[eb.r_a/k for k in eb.k]], dtype=object)
    wcf = np.array([[eb.r*(2*i+1-k)/k for i, k in zip(idx, eb.k)]])
    tubes = ec.EdgeTubes(eb.r, eb.k)
    tubes.idx.append(idx)
    ec.edge_box_Q(eb, wc, hw, wcf, tubes)
    tubes.finish()
    if not ec.f6_in_edge(tubes):
        raise ValueError("origin failed in the published grid checker")
    offset = fraction(eb.r)/16
    sides = {}
    for side in "hv":
        c, g, q = [tubes.pred[side][i][0] for i in range(3)]
        radius = float(tubes.rho[side][0])
        rows = [[float(c[a]), *map(float, g[a]), *map(float, q[a])] for a in range(7)]
        values = [fraction(row[0]) + offset*sum(map(fraction, row[1:5]))
                  + offset**2*sum(map(fraction, row[5:])) for row in rows]
        if not all(abs(x) < fraction(radius) for x in values):
            raise ValueError("exact dyadic strict inclusion failed")
        sides[side] = {"radius_hex":radius.hex(), "predictor_hex":[[x.hex() for x in row] for row in rows],
                       "exact_max_abs_at_zero":str(max(map(abs, values)))}
    return {"upstream_commit":COMMIT, "certificate_sha256":CERTIFICATE,
            "upstream_receipt_sha256":digest(src/"results/arb_receipt.json"),
            "versions":{name:importlib.metadata.version(name) for name in ["numpy","scipy","python-flint"]},
            "whole_ball":{"published_c1_boxes":edge["c1_boxes"], "published_fourier":fourier,
                          "replay_passed":True, "residual_monomials":exponents.nrows(),
                          "real_imaginary_coefficients_by_sixth_root":weights,
                          "replay_q":float(whole["graph"]["q"]), "replay_tau":float(whole["graph"]["tau"])},
            "grid":{"chart":ed["chart"], "first_origin_cell":idx, "subdivisions":eb.k,
                    "radius_hex":eb.r.hex(), "offset_in_all_four_coordinates":str(offset),
                    "quadratic_monomials":list(map(list, tm.MONO)), "sides":sides}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = verify(args.source.resolve())
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
