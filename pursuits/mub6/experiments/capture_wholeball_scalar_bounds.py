"""Replay the unmodified source and retain the exact inputs to its final scalar inequalities."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from capture_atlas_center_sides import capture, endpoints, rational
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert

SCALARS = ("ra", "u", "x", "beta", "c", "d", "L3", "b0", "a2", "L3a",
           "tau", "ep", "eu", "t3", "t4", "L5", "base", "qbase", "q", "ndirect", "nrec")


def replay(checkout, index):
    atlas = load_cert(ATLAS)
    row = atlas["seeds"][index]
    enclosed = {}

    def capture_original(locals_):
        # wholeball_c1 resets the flint context before its frame returns.
        from flint import ctx
        old = ctx.prec
        try:
            ctx.prec = 224
            enclosed.update({name: endpoints(locals_[name]) for name in SCALARS})
        finally:
            ctx.prec = old

    details = capture(checkout, index, atlas=atlas, wholeball_return=capture_original)
    return scalar_witness(row, details, enclosed)

def scalar_witness(row, details, enclosed):
    index = details["seed_index"]
    if set(enclosed) != set(SCALARS):
        raise ValueError("missing an input from the original source")
    hi = {k: rational(v[1]) for k, v in enclosed.items()}
    radius = Fraction.from_float(float.fromhex(row["r"]))
    budget = Fraction.from_float(float.fromhex(row["n"]))
    if rational(enclosed["ra"][0]) != radius or hi["ra"] != radius:
        raise ValueError("inexact source radius")
    if rational(enclosed["tau"][0]) != hi["tau"]:
        raise ValueError("inexact proposed correction radius")
    residual = hi["t3"]*radius**3/6 + hi["t4"]*radius**4/24 + hi["L5"]*radius**5/120
    base = hi["u"]*radius + hi["beta"]*radius**2/2
    qbase = hi["c"]*radius + hi["a2"]*radius**2/2 + hi["L3a"]*radius**3/6
    q = qbase + (hi["d"] + hi["L3"]*hi["x"]**2*base)*hi["tau"] + hi["L3"]*hi["x"]**3*hi["tau"]**2/2
    error = hi["beta"]*radius**2/2 + hi["x"]*hi["tau"] + hi["ep"] + radius*hi["eu"]
    if not (all(hi[k] >= 0 for k in SCALARS)
            and q < 1 and residual + q*hi["tau"] < hi["tau"] and error < budget):
        raise ValueError("the independently rounded rational inequalities did not close")
    return {"source_commit": details["upstream_commit"], "source_atlas_sha256": EXPECTED_SHA256,
            "seed_index": index, "r_hex": row["r"], "n_hex": row["n"], "arb_bits": 224,
            "source_file": "proof/seed_atlas/cert/wholeball.py",
            "versions": details["versions"], "encoding": details["encoding"], "intervals": enclosed}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--seed", type=int, default=0)
    args = p.parse_args()
    args.output.write_text(json.dumps(replay(args.checkout.resolve(), args.seed), sort_keys=True, indent=2) + "\n")
