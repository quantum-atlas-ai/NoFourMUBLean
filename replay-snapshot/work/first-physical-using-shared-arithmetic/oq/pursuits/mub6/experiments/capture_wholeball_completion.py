"""Retain small dyadic proposals for the forced D block and its right preconditioner."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from capture_atlas_center_sides import capture, endpoints, rational
from check_seed_atlas_cap_rows import EXPECTED_SHA256

SCALE = 2**31


def proposals(checkout, seed):
    points = {}

    def collect(source):
        from flint import ctx
        old = ctx.prec
        try:
            ctx.prec = 224
            def dyadic(z):
                return round(sum(map(rational,endpoints(z)),Fraction())*SCALE/2)
            def table(a):
                return [[[dyadic(a[i,j].real),dyadic(a[i,j].imag)] for j in range(a.ncols())] for i in range(a.nrows())]
            points["completion"] = table(source["H"])
            points["right_preconditioner"] = table(source["B"].conjugate().transpose().inv())
        finally:
            ctx.prec = old

    rec = capture(checkout,seed,wholeball_return=collect)
    if set(points) != {"completion","right_preconditioner"}:
        raise ValueError("missing original full-phase data")
    return {"upstream_commit":rec["upstream_commit"],"source_atlas_sha256":EXPECTED_SHA256,
            "seed_index":seed,"versions":rec["versions"],"scale":SCALE,
            "encoding":"Each pair is the signed real and imaginary numerator divided by scale.",**points}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,default=0)
    a=p.parse_args()
    a.output.write_text(json.dumps(proposals(a.checkout.resolve(),a.seed),sort_keys=True,indent=2)+"\n")
