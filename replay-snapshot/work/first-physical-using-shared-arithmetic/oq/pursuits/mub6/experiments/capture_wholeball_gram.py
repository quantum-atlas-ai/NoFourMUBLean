"""Extract the unmodified release's real 30 by 21 normal Jacobian tube and integer left witness."""
import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path
from capture_atlas_center_sides import capture, endpoints, rational, matrix
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert


def gram_witness(root, index):
    record = None

    def capture_original(frame):
        nonlocal record
        from flint import ctx
        old = ctx.prec
        try:
            ctx.prec = 224
            actual = matrix(frame["J"] * frame["X"], endpoints)
            left = [[round(Fraction(sum(map(rational, endpoints(frame["W"][i,k]))), 2)*64)
                     for k in range(30)] for i in range(21)]
            ref = [[round(Fraction(sum(map(rational, e)), 2)*4096) for e in row] for row in actual]
            if any(max(abs(rational(p)-Fraction(m,4096)) for p in e) > Fraction(1,256)
                   for values, bins in zip(actual, ref) for e, m in zip(values, bins)):
                raise ValueError("source enclosure escapes a retained component box")
            miss = [sum(abs((262144 if i==j else 0) - sum(l*r[j] for l,r in zip(left[i],ref)))
                        for j in range(21)) for i in range(21)]
            if not (3*max(miss) < 262144 and max(sum(map(abs,row)) for row in left) <= 256):
                raise ValueError("source rectangular left preconditioner was too weak")
            record = {"normal_jacobian": actual, "reference_scaled_4096":ref, "left_scaled_64":left,
                      "maximum_scaled_defect": max(miss)}
        finally:
            ctx.prec = old

    info = capture(root, index, atlas=load_cert(ATLAS), wholeball_return=capture_original)
    if record is None:
        raise ValueError("missing original wholeball_c1 return")
    return {"upstream_commit":info["upstream_commit"],"source_atlas_sha256":EXPECTED_SHA256,
            "seed_index":index,"encoding":info["encoding"],"arb_bits":224,"versions":info["versions"],**record}


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,default=0)
    a=p.parse_args()
    data=json.dumps(gram_witness(a.checkout.resolve(),a.seed),separators=(",",":"),sort_keys=True).encode()
    a.output.write_bytes(gzip.compress(data,mtime=0))
