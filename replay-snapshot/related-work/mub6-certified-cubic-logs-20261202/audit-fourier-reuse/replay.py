"""Read the upstream git blob and witness bytes and independently check each row."""
import gzip
import hashlib
import json
import subprocess
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path

root = Path("/home/agony/.qatlas-lean-lib/tmp")
logs = root / "mub6-certified-cubic-logs-20261202"
src = root / "mub6-single-pursuit-20261203/pursuits/mub6"
upstream = root / "mub6-intake-20261201/no-four"
rev = "827b48379bf52fc0272654afe54f682f7eb77036"
blob = subprocess.check_output(["git","-C",str(upstream),"show",rev + ":proof/seed_atlas/results/seed_atlas_certificate.json.gz"])
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(blob) == "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
seeds = json.loads(gzip.decompress(blob))["seeds"]
raw_bounds = (src/"notes/atlas-tangent-norm-bounds.json.gz").read_bytes()
bounds = json.loads(gzip.decompress(raw_bounds))
assert bounds["upstream"] == rev and bounds["atlas_sha256"] == sha(blob)
raw_witness = gzip.decompress((logs/"fourier-seed-reuse-exact.json.gz").read_bytes())
witness = json.loads(raw_witness)
assert len(seeds)==len(bounds["bounds"])==2775
assert len(set(rec["index"] for rec in witness))==len(witness)
getcontext().prec=60
dec = lambda q: Decimal(q.numerator)/Decimal(q.denominator)
rad = F(7,40)
lo,hi = (F(n,10**20) for n in (314159265358979323846,314159265358979323847))
def atan_bounds(d):
    def partial(n):
        return sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(n))
    return partial(30),partial(31)
a,b=atan_bounds(5); c,d=atan_bounds(239)
assert lo < 16*a-4*d <= 16*b-4*c < hi
# (5+i)^4(239-i) has equal positive real and imaginary parts.
re,im=1,0
for x,y in [(5,1)]*4+[(239,-1)]:
    re,im=re*x-im*y,re*y+im*x
assert 0<re==im
def hexq(t):
    mant,power=t.lower().split("p")
    a,b=mant.split(".")
    return F(int(a+b,16))*F(2)**(int(power)-4*len(b))
pairs=list(combinations(range(6),2))
def deltas(arr):
    return [arr[6*i+j]+arr[6*u+v]-arr[6*i+v]-arr[6*u+j]
            for i,u in pairs for j,v in pairs]
def det(A,n):
    total=0
    for perm in permutations(range(n)):
        value=(-1)**sum(perm[i]>perm[j] for i,j in combinations(range(n),2))
        for i,j in enumerate(perm):
            value *= A[i][j]
        total += value
    return total
rows=[]
for w in witness:
    idx=w["index"]
    assert type(idx) is int and 0<=idx<len(seeds)
    s=seeds[idx]
    p=list(map(hexq,s["P"])); u=list(map(hexq,s["U"]))
    r,n,lam=(hexq(x) for x in (s["r"],s["n"],bounds["bounds"][idx][1]))
    budget=rad-r*lam-n
    assert min(lam,r,n,budget)>0 and budget==F(w["budget"])
    assert len(p)==36 and len(u)==144
    scale=max([lam.denominator]+[q.denominator for q in u])
    u=[int(q*scale) for q in u]
    l=int(lam*scale)
    G=[[(l*l if i==j else 0)-sum(u[z+i]*u[z+j] for z in range(0,144,4))
        for j in range(4)] for i in range(4)]
    assert all(det(G,m)>0 for m in range(1,5)), idx
    rs,cs,wind=w["rows"],w["columns"],w["winding"]
    assert all(type(x) is int for x in rs+cs+wind)
    assert sorted(rs)==sorted(cs)==list(range(6)) and len(wind)==36
    k=[a*b%6+6*v for a in rs for b in cs for v in [wind[6*rs.index(a)+cs.index(b)]]]
    dp,dk=deltas(p),deltas(k)
    moments=(sum(x*x for x in dp),sum(x*y for x,y in zip(dp,dk)),sum(y*y for y in dk))
    squares=[(moments[0]-2*pi*moments[1]/3+pi**2*moments[2]/9)/36 for pi in (lo,hi)]
    assert squares==[F(w["center_square_lo"]),F(w["center_square_hi"])],idx
    assert 0<=min(squares) and max(squares)<budget**2,idx
    margin=dec(budget)-dec(max(squares)).sqrt()
    rows.append((margin,idx,budget,max(squares)))
worst=min(rows)
eps=F(int(worst[0]*10**12),10**12)
assert all(b>eps and q < (b-eps)**2 for _,i,b,q in rows)
print(json.dumps({"upstream":rev,"atlas_blob_sha":sha(blob),"bounds_compressed_sha":sha(raw_bounds),"witness_uncompressed_sha":sha(raw_witness),"unique_verified":len(rows),"rectangle_count_per_endpoint":225,"endpoints_exact_values_checked":2*len(rows),"positive_leading_gram_minors":4*len(rows),"machin_inside_endpoints":True,"index_min":min(w[1] for w in rows),"index_max":max(w[1] for w in rows),"least_margin_seed":worst[1],"least_margin_approx":str(worst[0]),"common_margin_strict_rational_lower":str(eps)},indent=2))
