"""Select exact source-angle extremes and replay the center-side numerical predicates."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import time
import os
import tempfile

from capture_atlas_center_sides import COMMIT, capture, verify_arithmetic
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert
from export_atlas_center_intervals import dyadic
from export_atlas_center_trig import D, DEPTH, trace

ERR = Fraction(1, 2**241)


def encode_q(x):
    return [x.numerator, x.denominator]


def source_extremes():
    rows = load_cert(ATLAS)["seeds"]
    orientations = Counter()
    peaks = []
    for i, row in enumerate(rows):
        if row["gauge"] != "hor":
            raise ValueError("unexpected source gauge")
        orientations[row["o"]] += 1
        pos = [Fraction.from_float(float.fromhex(x)) for x in row["P"]]
        theta = [Fraction.from_float(float.fromhex(x)) for x in row["theta0"]]

        def gauge(r, c):
            return pos[6*r+c]-pos[6*r]-pos[c]+pos[0]

        horizontal = [gauge(r,c) for r in (1,2) for c in (3,4,5)]
        vertical = [gauge(r,c) for c in (1,2) for r in (3,4,5)]
        max_abs = []
        for phases, th in ((horizontal,theta),(vertical,[theta[j] for j in (0,2,1,3)])):
            angles = phases+[phases[k]-phases[k+3] for k in range(3)]+th+[th[0]-th[2],th[1]-th[3]]
            max_abs.append(max(map(abs,angles)))
        peaks.append(max_abs)
    selected = {}
    for j, side in enumerate(("horizontal","vertical")):
        for pick, name in ((min,"minimum"),(max,"maximum")):
            idx = pick(range(len(rows)), key=lambda k: peaks[k][j])
            selected[f"{side}_{name}"] = {"seed":idx,"raw_abs_angle":encode_q(peaks[idx][j])}
    return {"original_atlas_sha256":EXPECTED_SHA256,"records":len(rows),
            "orientation_counts":dict(sorted(orientations.items())),"extremes":selected}


class Ball:
    def __init__(self, m, r):
        self.m, self.r = m, r

    def __add__(a,b):
        return Ball(a.m+b.m,a.r+b.r)

    def __sub__(a,b):
        return Ball(a.m-b.m,a.r+b.r)

    def __mul__(a,b):
        return Ball(a.m*b.m,abs(a.m)*b.r+abs(b.m)*a.r+a.r*b.r)


class Box:
    def __init__(self, re, im):
        self.re, self.im = re, im

    def __add__(a,b):
        return Box(a.re+b.re,a.im+b.im)

    def __sub__(a,b):
        return Box(a.re-b.re,a.im-b.im)

    def __mul__(a,b):
        return Box(a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re)

    def conjugate(a):
        return Box(a.re,Ball(-a.im.m,a.im.r))


def trig_point(x):
    t=x/2**DEPTH
    a, ends=trace(x)
    half = Fraction(1,2**497)
    c_step=abs(t)**4*Fraction(5,96)+abs((1-t*t/2)-Fraction(a[0],D))+Fraction(2,D)
    s_step=abs(t)**5/100+abs((t-t**3/6)-Fraction(a[1],D))+Fraction(2,D)
    if not (abs(t)<=1 and c_step<=half and s_step<=half):
        raise ValueError("Mathlib sine/cosine initial remainder certificate exceeds its budget")
    return tuple(Fraction(n,D) for n in ends[-1])


def check(record,side):
    verify_arithmetic(side)
    vals = []
    for kind, field in (("side","p"),("seed","theta")):
        v = list(map(dyadic,side[field]))
        vals.append([sum(a*b for a,b in zip(row,v)) for row in record[kind+"_exponents"]])
    sx, tx = vals
    points = {x:trig_point(x) for x in set(sx+tx)}
    eps = dyadic(side["epsilon"])
    if eps!=Fraction(1,2**100):
        raise ValueError("source radius changed")
    f_margins = []
    j_margins = []
    for i in range(6):
        start=3*(i%3)
        f=sum(points[xs[k]][i//3] for k in range(start,start+3) for xs in (sx,tx))
        lo,hi=map(dyadic,side["F_center"][i][0])
        f_margins.append(min(f-6*ERR-lo,hi-f-6*ERR))
        for j in range(6):
            mid=rad=Fraction()
            for k in range(start,start+3):
                c,s=points[sx[k]]
                row=record["side_exponents"][k]
                shift=sum(map(abs,row))*eps
                mid+=row[j]*(-s if i<3 else c)
                rad+=abs(row[j])*(ERR+(abs(c if i<3 else s)+ERR)*shift+shift*shift/2)
            lo,hi=map(dyadic,side["J_tube"][i][j])
            j_margins.append(min(mid-rad-lo,hi-mid-rad))
    if min(f_margins+j_margins)<0:
        raise ValueError("source residual or Jacobian interval misses the analytic enclosure")
    centers = [Box(Ball(points[x][0],ERR+eps),Ball(-points[x][1],ERR+eps)) for x in sx[:6]]
    a,b,c,d,e,f=centers
    pos=a*e+b*f+c*d
    neg=a*f+b*d+c*e
    det=pos-neg
    signature=(pos+neg)*det*det*(a*b*c*d*e*f).conjugate()
    lo=signature.im.m-signature.im.r
    hi=signature.im.m+signature.im.r
    positive=(record["source_orientation"]==1)==(side["side"]=="horizontal")
    if not (lo>0 if positive else hi<0):
        raise ValueError("source orientation interval does not certify the required sign")
    return {"side":side["side"],"orientation":1 if positive else -1,"distinct_angles":len(points),
            "refined_abs_angle":encode_q(max(map(abs,sx+tx))),"f_rows":6,"jacobian_entries":36,
            "f_min_margin":encode_q(min(f_margins)), "j_min_margin":encode_q(min(j_margins)),
            "signature_hundredths_outer":[(lo*100).__floor__(), (hi*100).__ceil__()]}


def write_gzip(path, value):
    raw=(json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")
    with tempfile.NamedTemporaryFile(dir=path.parent,delete=False) as stream:
        tmp=Path(stream.name)
    try:
        with tmp.open("wb") as stream, gzip.GzipFile(filename="",fileobj=stream,mode="wb",mtime=0) as archive:
            archive.write(raw)
        os.replace(tmp,path)
    finally:
        tmp.unlink(missing_ok=True)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--select",action="store_true")
    parser.add_argument("--checkout",type=Path)
    parser.add_argument("--resume",action="store_true",help="recheck and reuse individual complete records")
    parser.add_argument("--output",type=Path)
    parser.add_argument("--center-only",action="store_true",help="replay just the two original certified_side calls")
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--seeds",nargs="+",type=int)
    group.add_argument("--range",nargs=2,type=int,metavar=("START","STOP"))
    parser.add_argument("--keep-going",action="store_true",help="retain failed seed indices and check later records")
    args=parser.parse_args()
    if args.select:
        print(json.dumps(source_extremes(),sort_keys=True))
        return
    seeds=range(*args.range) if args.range else args.seeds
    if not args.checkout or not args.output or not seeds:
        parser.error("pass --select or --checkout, --output and --seeds/--range")
    if any(i<0 or i>=2775 for i in seeds):
        parser.error("seed must be in 0..2774")
    args.output.mkdir(parents=True,exist_ok=True)
    atlas=load_cert(ATLAS)
    def run(i):
        start=time.perf_counter()
        target=args.output/f"seed-{i:04d}.json.gz"
        if args.resume and target.exists():
            existing=json.loads(gzip.decompress(target.read_bytes()))
            record=existing["record"]
            row=atlas["seeds"][i]
            if (existing["seed"]!=i or record["seed_index"]!=i or record["upstream_commit"]!=COMMIT
                or record["source_atlas_sha256"]!=EXPECTED_SHA256 or record["source_theta0_hex"]!=row["theta0"]
                or record["source_orientation"]!=row["o"] or record["source_n_hex"]!=row["n"]
                or (record.get("scope")=="original_center_sides_only")!=args.center_only
                or existing["numerical_checks"]!=[check(record,side) for side in record["sides"]]):
                raise ValueError(f"checkpoint identity or predicate mismatch for seed {i}")
            print(i,"resumed",hashlib.sha256(target.read_bytes()).hexdigest(),flush=True)
            return
        record=capture(args.checkout.resolve(),i,atlas=atlas,center_only=args.center_only)
        sides=[check(record,side) for side in record["sides"]]
        sha=write_gzip(target,{"seed":i,"record":record,"numerical_checks":sides})
        print(i,sha,round(time.perf_counter()-start,2),[s["signature_hundredths_outer"] for s in sides],flush=True)


    failed=[]
    for i in seeds:
        try:
            run(i)
        except Exception as exc:
            if not args.keep_going:
                raise
            failed.append({"seed":i,"error":f"{type(exc).__name__}: {exc}"})
            print("FAILED",i,failed[-1]["error"],flush=True)
    if failed:
        write_gzip(args.output/f"failures-{min(seeds):04d}-{max(seeds):04d}.json.gz",failed)
        raise SystemExit(f"{len(failed)} center witnesses left unresolved")


if __name__=="__main__":
    main()
