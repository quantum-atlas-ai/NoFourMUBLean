"""Capture exact center-side Krawczyk data from an unmodified pinned NoFourMUBS checkout."""

import argparse
from fractions import Fraction
import gzip
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert

COMMIT = "827b48379bf52fc0272654afe54f682f7eb77036"
CODE = Path("proof/seed_atlas/cert")
FILES = ["wholeball.py", "wholeball_basis.json", "seedcert.py", "tmarb.py"]


def exact(a):
    if not a.is_exact():
        raise ValueError("an exact binary point was expected")
    return [int(n) for n in a.man_exp()]


def endpoints(a):
    return [exact(a.lower()), exact(a.upper())]


def matrix(a, scalar):
    return [[scalar(a[i,j]) for j in range(a.ncols())] for i in range(a.nrows())]


def rational(v):
    return Fraction(v[0]) * Fraction(2)**v[1]


def interval(v):
    return tuple(map(rational,v))


def image_abs(row, intervals, identity=0, subtract=False):
    lo = hi = Fraction(identity)
    for a,(x,y) in zip(row,intervals):
        if subtract: a = -a
        lo += min(a*x,a*y)
        hi += max(a*x,a*y)
    return max(abs(lo),abs(hi))


def verify_arithmetic(rec):
    y = [[rational(c) for c in row] for row in rec["Y"]]
    f = [interval(v[0]) for v in rec["F_center"]]
    jt = [[interval(x) for x in row] for row in rec["J_tube"]]
    n = len(y)
    b = max(image_abs(row,f) for row in y)
    q = max(sum(image_abs(y[i],[jt[k][j] for k in range(n)],i==j,True)
                for j in range(n)) for i in range(n))
    eps = rational(rec["epsilon"])
    if not (b <= rational(rec["b_bound"]) and q <= rational(rec["q_bound"]) < 1
            and rational(rec["b_bound"])+rational(rec["q_bound"])*eps < eps):
        raise ValueError("rational interval inequalities for the recorded side do not close")


def capture(root, index, *, atlas=None, center_only=False, wholeball_return=None):
    rev = subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    if rev != COMMIT:
        raise ValueError("expected the pinned upstream commit")
    subprocess.run(["git","-C",str(root),"diff","--exit-code","HEAD","--",
                    *[str(CODE/f) for f in FILES]],check=True)
    if str(root/CODE) not in sys.path:
        sys.path.insert(0,str(root/CODE))
    import seedcert
    import wholeball
    if Path(wholeball.__file__).resolve() != root/CODE/"wholeball.py" or Path(seedcert.__file__).resolve() != root/CODE/"seedcert.py":
        raise ValueError("source modules were loaded from another checkout")
    expected = {"numpy":"2.2.6", "python-flint":"0.9.0"}
    versions = {pkg:importlib.metadata.version(pkg) for pkg in expected}
    if versions != expected:
        raise ValueError(f"unexpected upstream arithmetic versions: {versions}")

    if atlas is None:
        atlas = load_cert(ATLAS)
    row=atlas["seeds"][index]
    ball=seedcert.Ball(row)
    hguess,vguess,ok=seedcert.centre_sides(ball)
    if not ok: raise ValueError("upstream center predictor failed")

    sides=[]
    def profile(frame,event,result):
        if (wholeball_return is not None and event=="return"
                and frame.f_code is wholeball.wholeball_c1.__code__ and result and result.get("ok")):
            wholeball_return(frame.f_locals)
        if frame.f_code is not wholeball.certified_side.__code__ or event!="return" or result is None:
            return
        x=frame.f_locals
        rec={"side":"horizontal" if not sides else "vertical",
             "theta":[exact(t) for t in x["theta"]],
             "p":[exact(t) for t in x["pv"]],"epsilon":exact(x["epsilon"]),
             "Y":matrix(x["Y"],exact),
             "F_center":matrix(x["F0"],endpoints), "J_tube":matrix(x["Jt"],endpoints),
             "q_bound":exact(x["q"]),"b_bound":exact(x["bmax"])}
        verify_arithmetic(rec)
        sides.append(rec)

    old=sys.getprofile()
    sys.setprofile(profile)
    try:
        if center_only:
            original_prec=wholeball.ctx.prec
            try:
                wholeball.ctx.prec=224
                th=[wholeball.arb(float(t)) for t in ball.theta0]
                wholeball.certified_side(th,hguess)
                wholeball.certified_side([th[k] for k in (0,2,1,3)],vguess)
                extra={"scope":"original_center_sides_only"}
            finally:
                wholeball.ctx.prec=original_prec
        else:
            result=wholeball.wholeball_c1(ball.theta0,ball.Mth,ball.r,ball.o,ball.P,ball.U,hguess,vguess)
            if not result.get("ok") or not result["n_record"]<=ball.n:
                raise ValueError("the complete upstream whole-ball test did not accept this record")
            extra={"wholeball_binary64":{k:v.hex() for k,v in result.items()
                                         if type(v) is float and k!="seconds"}}
    finally:
        sys.setprofile(old)
    if len(sides)!=2:
        raise ValueError("the upstream run did not produce both original centers")
    return {"upstream_commit":COMMIT,"source_atlas_sha256":EXPECTED_SHA256,"seed_index":index,
            "versions":versions,"arb_prec_bits":224,
            "encoding":"[signed integer mantissa, binary exponent], bounds are [lower, upper]",
            "side_exponents":[[int(x) for x in row] for row in wholeball.SIDE_A],
            "seed_exponents":[[int(x) for x in row] for row in wholeball.SEED_A],
            "sides":sides,**extra,
            "source_n_hex":row["n"],"source_orientation":row["o"],"source_theta0_hex":row["theta0"]}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("checkout",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int,default=0)
    a=p.parse_args()
    if not 0<=a.seed<2775: p.error("seed out of range")
    witness=capture(a.checkout.resolve(),a.seed)
    content=(json.dumps(witness,sort_keys=True,separators=(",",":"))+"\n").encode("ascii")
    with a.output.open("wb") as f,gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0) as z:
        z.write(content)
    print("C1 seed",a.seed,"whole-ball remainder",float.fromhex(witness["wholeball_binary64"]["n_record"]))
    for rec in witness["sides"]:
        print(rec["side"], "q <=",float(rational(rec["q_bound"])),
              "b <=",float(rational(rec["b_bound"])), "epsilon",rec["epsilon"])
