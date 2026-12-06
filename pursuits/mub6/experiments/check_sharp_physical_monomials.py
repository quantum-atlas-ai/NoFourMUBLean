"""Check the sharp monomial budgets using the *planned actual Lean boxes*.

The captured Arb boxes alone are not enough.  Use the actual proposed H/U/H2/W
radii and exact frozen frame, and retain all ninety original rows.  This is a
numerical preflight; it cannot replace the source-enclosure and Lean consumers.
"""
import argparse
import gzip
import hashlib
import itertools
import json
from math import isqrt
from fractions import Fraction as F
from pathlib import Path

from plan_sharp_actual_tensor_bounds import (
    cprod, frame_exact, mul, neg, round_box, sub, summ,
    ERR_H, ERR_U, ERR_H2, ERR_W, Q, QH,
)
from check_sharp_normal_monomials import gram_positive, vector_square_upper, abs_upper, total


def bounds(box):
    m, r = box
    return m-r, m+r


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def curvature_certificate(entries, bound):
    """Exact factor certificate at the midpoint; reserve 8/2^32 for
    the true difference of two Hessian boxes in Frobenius norm."""
    raw = [[int(entries[4*i+j][0]*Q) for j in range(4)] for i in range(4)]
    assert all(F(raw[i][j],Q)==entries[4*i+j][0] for i in range(4) for j in range(4))
    c = bound-F(8,2**32)
    s = c-F(1,2**30)
    delta = F(1,2**40)
    if s<=0 or s*s+4*delta>c*c:
        return None
    gram = [[F(sum(a*b for a,b in zip(u,v)),Q*Q) for v in raw] for u in raw]
    A = [[s*s*(i==j)-gram[i][j] for j in range(4)] for i in range(4)]
    L = [[F(i==j) for j in range(4)] for i in range(4)]
    D = []
    for j in range(4):
        d = A[j][j]-sum(L[j][k]**2*D[k] for k in range(j))
        if d<=0:
            return None
        D.append(d)
        for i in range(j+1,4):
            L[i][j]=(A[i][j]-sum(L[i][k]*L[j][k]*D[k] for k in range(j)))/d
    def scale(l,d):
        z=l*l*d*Q*Q
        n=isqrt(z.numerator//z.denominator)
        return n if l>=0 else -n
    factor=[[scale(L[i][j],D[j]) for j in range(4)] for i in range(4)]
    defect=max(abs(gram[i][j]+F(sum(a*b for a,b in zip(factor[i],factor[j])),Q*Q)-s*s*(i==j))
               for i in range(4) for j in range(4))
    if defect>delta:
        return None
    return {"numerator":raw,"factor":factor,"denominator":Q,"s":str(s),"c":str(c),
            "delta":str(delta),"defect":str(defect)}


def check(packet, old, frame):
    src = packet["source_matrices"]
    H = [[tuple(round_box(x,QH,ERR_H) for x in c) for c in r] for r in src["H"]]
    U = [[round_box(x,Q,ERR_U) for x in r] for r in src["U"]]
    H2 = [[round_box(x,Q,ERR_H2) for x in r] for r in src["H2"]]
    W = [[round_box(x,Q,ERR_W) for x in r] for r in src["W"]]
    X = frame_exact(frame)
    pairs = list(itertools.combinations(range(6),2))
    rows = [(p,i,j,k) for p,(i,j) in enumerate(pairs) for k in range(6)]
    z = [cprod(H[i][k],(H[j][k][0],neg(H[j][k][1]))) for _,i,j,k in rows]
    diff = lambda M: [[sub(a,b) for a,b in zip(M[6*i+k],M[6*j+k])] for _,i,j,k in rows]
    v, h, x = map(diff,(U,H2,X))
    # Original r_a stored with the same rational upper endpoint as the scalar table.
    from check_sharp_normal_tensors import interval
    ra = interval(packet["scalar"]["ra"])[1]
    results = []
    bad = []
    # The amplitude can be enclosed much more tightly through the global
    # operator gap ||W-W0|| than independent per-entry boxes.  For this first
    # preflight use the more conservative entrywise version, with bounded
    # uniform dyadic lifts only if required.
    for n,(p,i,j,k) in enumerate(rows):
        item=old["terms"][n]
        assert item["row"]==n
        orig=[F(item[q]) for q in ("amp","velocity","curv","normal")]
        comp=[cprod((W[o][p],neg(W[o][15+p])),z[n]) for o in range(21)]
        re, im = (list(map(bounds, col)) for col in zip(*comp))
        a, c = vector_square_upper(re), vector_square_upper(im)
        # Match the actual Lean midpoint-radius crossBox, including the
        # conservative radius of each product.  The second column has the
        # opposite sign; taking absolute value makes this immaterial.
        cr = summ(mul(u,w) for u,w in comp)
        b = abs(cr[0])+cr[1]
        vel = vector_square_upper(list(map(bounds,v[n])))
        normal = vector_square_upper(list(map(bounds,x[n])))
        curv = [list(map(bounds,h[n][4*l:4*l+4])) for l in range(4)]
        def amp_good(t):
            return t*t>=a and t*t>=c and (t*t-a)*(t*t-c)>=b*b
        def curv_good(t):
            try:
                return gram_positive(curv,t)>0 and curvature_certificate(h[n],t) is not None
            except AssertionError:
                return False
        tests=(amp_good,lambda t:t*t>=vel,curv_good,lambda t:t*t>=normal)
        revised=[]
        for idx,(t,ok) in enumerate(zip(orig,tests)):
            if ok(t):
                revised.append(t);continue
            bad.append((n,idx))
            # Smallest nonnegative integer multiple of 2^-30 which passes.
            lo,hi=0,1
            while not ok(t+F(hi,2**30)):
                hi*=2
                assert hi<=2**20,(n,idx)
            while hi-lo>1:
                m=(lo+hi)//2
                if ok(t+F(m,2**30)):hi=m
                else:lo=m
            revised.append(t+F(hi,2**30))
        amp,vv,hh,nn=revised
        speed=vv+ra*hh
        term=amp*nn*(speed**3+3*hh*speed)
        fifth=amp*(speed**5+10*hh*speed**3+15*hh**2*speed)
        results.append({"row":n,"p":p,"k":k,"amp":str(amp),"velocity":str(vv),"curv":str(hh),"normal":str(nn),"speed":str(speed),
                        "term":str(term),"fifth_term":str(fifth),
                        "added":[str(a-b) for a,b in zip(revised,orig)],
                        "amp_a_upper":str(a),"amp_c_upper":str(c),"amp_b_upper":str(b),
                        "velocity_sq_upper":str(vel),"normal_sq_upper":str(normal),
                        "curvature_min_pivot_approx":float(gram_positive(curv,hh)),
                        "curvature_certificate":curvature_certificate(h[n],hh)})
    bound=sum(F(t["term"]) for t in results)
    fifth=sum(F(t["fifth_term"]) for t in results)
    assert bound<F("47.16") and fifth<F("107.618"),(float(bound),float(fifth))
    return {"scope":"actual planned H/U/H2/W enclosure preflight; all physical interval bindings and operator checks require Lean",
            "seed":3,"ra":str(ra),"L3a_bound":"1179/25","L5_bound":"53809/500",
            "sum":str(bound),"sum_approx":float(bound),"L5_sum":str(fifth),"L5_sum_approx":float(fifth),
            "changed_budget_count":len(bad),"changed_fields":bad,
            "max_added":str(max(F(a) for t in results for a in t["added"])),"terms":results}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path);p.add_argument("old",type=Path);p.add_argument("frame",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args()
    result=check(read(a.packet),json.loads(a.old.read_text()),a.frame)
    result.update(packet_sha256=sha(a.packet),old_sha256=sha(a.old),frame_sha256=sha(a.frame))
    a.out.write_text(json.dumps(result,indent=2)+"\n")
    print("revised fields",result["changed_budget_count"],"max lift",float(F(result["max_added"])),"L3a",result["sum_approx"],"L5",result["L5_sum_approx"])
