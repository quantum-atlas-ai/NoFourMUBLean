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
A=[vals(col,[0,1,2,3]) for col in lut];B=[vals(col,[4,5]) for col in lut]
t0=time.monotonic(); counts=[0]*7; examples=[None]*7;lo2=lo**2;hi2=hi**2
for a in range(n**3):
 for b in range(n**2):
  for i in range(6):
   x,y=A[i][a];u,v=B[i][b];z=(x+u)**2+(y+v)**2
   if z<lo2 or z>hi2:break
  else:i=6
  counts[i]+=1
  if examples[i] is None:examples[i]=a*n*n+b
print('counts by first rejection column, then remaining:',counts,examples,time.monotonic()-t0)
