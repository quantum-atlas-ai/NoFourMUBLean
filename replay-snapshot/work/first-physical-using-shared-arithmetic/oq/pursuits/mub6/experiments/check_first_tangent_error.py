"""Exact source arithmetic for the common frozen frame and the first record's tangent error."""
import argparse
from fractions import Fraction as F
import gzip
import hashlib
import itertools
import json
from pathlib import Path

from capture_atlas_center_sides import COMMIT
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert
from export_atlas_frozen_basis import SOURCE_SHA

ROOT=Path(__file__).resolve().parents[1]


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in zip(*b,strict=True)] for row in a]


def flatten_binary(row,key,n):
    values=[F.from_float(float.fromhex(v)) for v in row[key]]
    return [values[i:i+n] for i in range(0,len(values),n)]


def frame_entry(slot,cell):
    i,j=cell
    a,b=slot
    return F(36*(i==a and j==b)-6*(i==a)-6*(j==b)+1,36)


def score(basis_file):
    if hashlib.sha256(basis_file.read_bytes()).hexdigest()!=SOURCE_SHA:
        raise ValueError("unexpected source frozen basis")
    basis=json.loads(basis_file.read_bytes())
    src=load_cert(ATLAS)["seeds"][0]
    hraw=(ROOT/"notes/seed0-forced-completion-points.json").read_bytes()
    traw=(ROOT/"notes/seed0-normal-tangent-proposals.json.gz").read_bytes()
    hp=json.loads(hraw)
    prop=json.loads(gzip.decompress(traw))
    if any((v["upstream_commit"],v["source_atlas_sha256"],v["seed_index"])!=(COMMIT,EXPECTED_SHA256,0)
           for v in (hp,prop)):
        raise ValueError("unexpected matrix proposal source")
    T=[[F.from_float(float.fromhex(t))for t in row]for row in basis["T_hex"]]
    all_cells=list(itertools.product(range(6),repeat=2))
    seed_cells=list(itertools.product((1,2),repeat=2))
    free=list(map(tuple,basis["free_indices"]))
    V=[[frame_entry(a,s) for a in seed_cells]for s in all_cells]
    X=mm([[frame_entry(a,s) for a in free]for s in all_cells],T)
    gram=mm(list(zip(*X)),X)
    row_bound=max(sum(map(abs,r)) for r in gram)
    X_bound=1+F(1,10**12)
    if row_bound>X_bound**2:
        raise ValueError("normal-frame spectral row bound failed")

    Z=[[F(v,prop["denominator"])for v in r]for r in prop["normal_tangent"]]
    VM=mm(V,flatten_binary(src,"Mth",4))
    XZ=mm(X,Z)
    U0=[[a+b for a,b in zip(r,s)]for r,s in zip(VM,XZ)]
    U=flatten_binary(src,"U",4)
    delta_sq=sum((a-b)**2 for r,s in zip(U,U0)for a,b in zip(r,s))
    delta_bound=F(1,2**28)
    if delta_sq>delta_bound**2:
        raise ValueError("tangent proposal/stored frame mismatch was too large")

    H=[[tuple(F(z,hp["scale"]) for z in y)for y in row]for row in hp["completion"]]
    radius=F(1,2**18)
    ju=[]
    for i,l in itertools.combinations(range(6),2):
        components=[]
        for k in range(6):
            a,b=H[i][k];c,d=H[l][k]
            err=(abs(a)+abs(b)+abs(c)+abs(d))*radius+2*radius**2
            # real_jac: real part of i H_ik conj H_lk, followed by its imaginary part.
            components.append((a*d-b*c,a*c+b*d,err))
        for idx in (0,1):
            for col in range(4):
                du=[U0[6*i+j][col]-U0[6*l+j][col] for j in range(6)]
                mid=sum(x*t[idx]for x,t in zip(du,components))
                err=sum(abs(x)*t[2]for x,t in zip(du,components))
                ju.append(abs(mid)+err)
    ju_sq=sum(x*x for x in ju)
    ju_bound=F(69,500000)
    if not ju_sq <= ju_bound**2:
        raise ValueError("actual J U0 Frobenius enclosure failed")
    W_bound=F(8,5)
    gap=delta_bound+X_bound*W_bound*ju_bound
    if not gap<F(1,4000):
        raise ValueError("overall first tangent budget failed")
    def rat(x):return [x.numerator,x.denominator]
    return {"scope":"exact arithmetic; the Euclidean matrix inequalities use the stated X,W hypotheses",
            "upstream_commit":COMMIT,"source_atlas_sha256":EXPECTED_SHA256,"seed_index":0,"normal_basis_sha256":SOURCE_SHA,
            "source_proposals_sha256":hashlib.sha256(traw).hexdigest(),"full_center_sha256":hashlib.sha256(hraw).hexdigest(),
            "normal_gram_max_row_sum":rat(row_bound),"normal_op_bound":rat(X_bound),
            "tangent_reference_distance_squared":rat(delta_sq),"tangent_reference_distance_bound":rat(delta_bound),
            "tangent_residual_frobenius_upper_squared":rat(ju_sq),"tangent_residual_frobenius_bound":rat(ju_bound),
            "canonical_inverse_bound":rat(W_bound),"tangent_error_upper":rat(gap),"rounded_tangent_error_bound":rat(F(1,4000))}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("basis",type=Path);p.add_argument("output",type=Path)
    a=p.parse_args();a.output.write_text(json.dumps(score(a.basis),sort_keys=True,indent=2)+"\n")
