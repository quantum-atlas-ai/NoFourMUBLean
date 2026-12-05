"""Read the first record's normal-coordinate tangent and Hessian proposals from an original replay."""
import argparse
from fractions import Fraction as F
import gzip
import json
from pathlib import Path
from capture_atlas_center_sides import capture, endpoints, rational
from check_seed_atlas_cap_rows import EXPECTED_SHA256


def capture_tangent(checkout,index):
    result={}
    def inspect(s):
        from flint import ctx
        old=ctx.prec
        try:
            ctx.prec=224
            def table(m):
                return [[round(sum(map(rational,endpoints(m[i,j])),F())*2**32/2) for j in range(m.ncols())] for i in range(m.nrows())]
            result['normal_tangent']=table(-(s['W']*s['J']*s['V']*s['M']))
            result['normal_hessian']=table(s['h2'])
        finally:
            ctx.prec=old
    rec=capture(checkout,index,wholeball_return=inspect)
    if not result:
        raise ValueError("the unmodified original whole-ball replay failed")
    return {'upstream_commit':rec['upstream_commit'],'source_atlas_sha256':EXPECTED_SHA256,'seed_index':index,
            'versions':rec['versions'],'denominator':2**32,**result}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,default=0)
    a=p.parse_args()
    a.output.write_bytes(gzip.compress(json.dumps(capture_tangent(a.checkout.resolve(),a.seed),sort_keys=True,separators=(',',':')).encode(),mtime=0))
