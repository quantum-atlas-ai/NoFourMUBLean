"""Capture exact square factors of the projected tensor spectral gaps for seed 2346."""

from fractions import Fraction as Q
from itertools import count
from pathlib import Path
import hashlib
import json
import sys

import check_fourier_group00_quadratic as quadratic
import check_fourier_group00_tangent as base
from prepare_group00_quadratic_frame_factors import rational_factor


def compute(seed):
    tangents=json.loads(base.RECEIPT.read_bytes())
    old=json.loads(quadratic.RECEIPT.read_bytes())["seeds"][str(seed)]
    labels=iter(("cubic_residual","quartic_residual","mixed_derivative","normal_derivative","quadratic_derivative"))
    data={}
    original=quadratic.interval_operator

    def capture(mids,radii,scale,known):
        label=next(labels)
        midpoint=Q(known)
        a=[[Q(x,scale) for x in row] for row in zip(*mids)]
        q=2**60
        epsilon=Q(1,2**40)
        for exponent in range(24,41):
            result=rational_factor(a,midpoint,Q(1,2**exponent),q)
            if result:
                target,factor,entry=result
                if entry<=epsilon and target**2+21*epsilon<=midpoint**2:
                    break
        else:
            raise ValueError(f"No rational complement at {label}")
        cap,checked=original(mids,radii,scale,known)
        assert checked==midpoint
        data[label]={
            "row_count":len(a),"column_count":len(a[0]),
            "midpoint_scale":scale,
            "midpoint_numerators_sha256":hashlib.sha256(json.dumps(mids,separators=(",",":")).encode()).hexdigest(),
            "box_width_numerators_sha256":hashlib.sha256(json.dumps(radii,separators=(",",":")).encode()).hexdigest(),
            "factor_scale":q,"factor_rows":factor,
            "defect_center":str(target),"entry_bound":str(epsilon),"actual_entry_error":str(entry),
            "midpoint_upper":str(midpoint),"full_box_upper":str(cap),
        }
        print(label,len(a[0]),float(entry),float(midpoint**2-target**2-21*epsilon),flush=True)
        return cap,checked

    quadratic.interval_operator=capture
    atlas=base.read_atlas()
    normal,xd=quadratic.scaled_columns(base.read_normal_columns(
        base.MUB6/"SeedAtlasFrozenFrameData.lean",base.MUB6/"SeedAtlasFrozenBasisData.lean"
    ))
    value=quadratic.calc_one(seed,tangents["seeds"][str(seed)],atlas,quadratic.delta_columns(xd),normal,old)
    assert value==old and len(data)==5
    return {
        "seed":seed,"quadratic_receipt_sha256":base.sha(quadratic.RECEIPT),
        "tangent_receipt_sha256":base.sha(base.RECEIPT),"tensors":data,
    }


if __name__=='__main__':
    seed=int(sys.argv[1])
    target=Path(sys.argv[2])
    data=compute(seed)
    with target.open('x') as out:
        json.dump(data,out,separators=(",",":"))
        out.write("\n")
