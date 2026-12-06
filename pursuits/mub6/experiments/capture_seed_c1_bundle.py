"""Capture several C1 witness families in one unmodified original whole-ball run.

Only exact source inputs and candidate data are retained. The scalar and
rectangular matrix checks are separate from the analytic C1 proof obligations.
"""
import argparse
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path

from capture_atlas_center_sides import capture,endpoints,rational,matrix
from capture_wholeball_scalar_bounds import SCALARS,scalar_witness
from check_seed_atlas_cap_rows import ATLAS,EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert
from export_wholeball_scalar_bounds import export


def bundle(checkout,index,*,atlas=None):
    if atlas is None: atlas=load_cert(ATLAS)
    data={}
    def inspect(s):
        from flint import ctx
        old=ctx.prec
        try:
            ctx.prec=224
            data["scalars"]={k:endpoints(s[k]) for k in SCALARS}
            def point(z,scale):
                return round(sum(map(rational,endpoints(z)),F())*scale/2)
            def real_table(a,scale):
                return [[point(a[i,j],scale) for j in range(a.ncols())] for i in range(a.nrows())]
            def complex_table(a,scale):
                return [[[point(a[i,j].real,scale),point(a[i,j].imag,scale)]
                         for j in range(a.ncols())] for i in range(a.nrows())]
            data["tangent"]={"denominator":2**32,
                "normal_tangent":real_table(-(s["W"]*s["J"]*s["V"]*s["M"]),2**32),
                "normal_hessian":real_table(s["h2"],2**32)}
            data["completion"]={"scale":2**31,
                "completion":complex_table(s["H"],2**31),
                "right_preconditioner":complex_table(s["B"].conjugate().transpose().inv(),2**31)}
            actual=matrix(s["J"]*s["X"],endpoints)
            left=real_table(s["W"],64)
            ref=[[round(sum(map(rational,e),F())*4096/2) for e in row] for row in actual]
            enclosure=all(max(abs(rational(p)-F(m,4096)) for p in e)<=F(1,256)
                for values,bins in zip(actual,ref) for e,m in zip(values,bins))
            miss=[sum(abs((262144 if i==j else 0)-sum(l*r[j] for l,r in zip(left[i],ref)))
                for j in range(21)) for i in range(21)]
            data["gram"]={"normal_jacobian":actual,"reference_scaled_4096":ref,
                "left_scaled_64":left,"maximum_scaled_defect":max(miss),
                "fixed_component_box_passes":enclosure,
                "fixed_left_bound_passes":3*max(miss)<262144 and max(sum(map(abs,row)) for row in left)<=256}
        finally:
            ctx.prec=old
    details=capture(checkout,index,atlas=atlas,wholeball_return=inspect)
    if set(data)!={"scalars","tangent","completion","gram"}:
        raise ValueError("incomplete original return capture")
    scalar=scalar_witness(atlas["seeds"][index],details,data.pop("scalars"))
    return {"scope":"Original source replay and exact candidate preflight, not physical C1",
            "seed":index,"atlas_sha256":EXPECTED_SHA256,"center":details,
            "scalar_witness":scalar,**data}


def generate(checkout,index,output,*,atlas=None):
    value=bundle(checkout,index,atlas=atlas)
    output.mkdir(parents=True,exist_ok=True)
    p=output/f"Seed{index:04}C1Bundle.json.gz"
    p.write_bytes(gzip.compress(json.dumps(value,sort_keys=True,separators=(",",":")).encode(),mtime=0))
    q=output/f"Seed{index:04}ScalarWitness.json"
    q.write_text(json.dumps(value["scalar_witness"],sort_keys=True,indent=2)+"\n")
    src=output/f"Seed{index:04}ScalarBounds.lean"
    src.write_text(export(q,index))
    print("seed",index,"bundle",hashlib.sha256(p.read_bytes()).hexdigest(),
          "fixed Gram checks",value["gram"]["fixed_component_box_passes"],value["gram"]["fixed_left_bound_passes"])
    return value


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,required=True)
    a=p.parse_args()
    if not 0<=a.seed<2775:p.error("seed index out of range")
    generate(a.checkout.resolve(),a.seed,a.output)
