import sys,itertools,time,json,gzip
from fractions import Fraction as F
from pathlib import Path
r=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203')
sys.path.insert(0,str(r/'pursuits/mub6/experiments'))
from export_first_hc1_input_check import released_centers,released_record_inputs
from check_seed_atlas_cap_rows import decode_dyadic
from check_seed0_first_order_pair import inputs
g,tab=inputs()
with gzip.open(r/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz') as f:seed=json.load(f)['seeds'][0]
P=released_centers(seed['P']); c=[round(x*576) for x in P]; rc=decode_dyadic(g['args_hex']['rcol'])
fuzz=F(33,1000);s=10**8
n=12
t=F(44,7)*(F(5,2*n)+F(49,20)*rc)+fuzz
lo=int((F(2449,1000)-t)*s);hi=-(-((F(49,20)+t)*s)//1)
print('band',lo,hi,flush=True)
lut=[[[tab[(0 if j==0 else ((2*k+1)*(288//n))-c[6*j+i])%576] if j!=0 else tab[(-c[i])%576] for k in range(n)] for j in range(6)] for i in range(6)]
# Partial sums of rows 0-3, and rows 4-5. One complex addition per column comparison.
def vals(col,js):
 return [(sum(k[0] for k in t),sum(k[1] for k in t)) for t in itertools.product(*(col[j] if j else [col[0][0]] for j in js))]
A=[vals(col,[0,1,2,3]) for col in lut];Btails=[vals(col,[4,5]) for col in lut]
B=1<<64
T=1<<62
U=sum(B**j for j in range(144))
def pack(x): return sum(v<<(64*j) for j,v in enumerate(x))
rhs=[(pack(x for x,y in v),pack(y for x,y in v),pack(x*x+y*y for x,y in v)) for v in Btails]
t0=time.monotonic(); cnt=[0]*12
rows=[]
for p in range(1728):
 mask=0
 for i in range(6):
  x,y=A[i][p]
  sa,sb,se=rhs[i]
  E=(x*x+y*y)*U+2*x*sa+2*y*sb+se
  mask|=E+(T-1-hi*hi)*U
  mask|=(T-1+lo*lo)*U-E
 bits=(mask & (T*U))//T; n=bits%(B-1)
 rows.append(n);cnt[p//144]+=n
print(cnt,sum(cnt),'seconds',time.monotonic()-t0)
