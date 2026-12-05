import gzip,itertools,json,math,time
import numpy as np
from fractions import Fraction as Q
from pathlib import Path
root=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203')/'pursuits/mub6'
with gzip.open(root/'notes/seed0-stagec-geometry.json.gz') as f:data=json.load(f)
def unpack(n):return [(n//192**i)%192 for i in range(5)]
vs=np.array([unpack(w) for w,n,d,m in data['labels']])
rad=np.array([n/d for w,n,d,m in data['labels']])
Dmax=3
bounds=[]
for depth in range(Dmax+1):
 D=192*2**depth
 caps=[]
 for w,n,d,m in data['labels']:
  a=6*D**2*Q(n,d)**2
  lo=-1; hi=max(0,math.ceil(a)+1)
  while lo+1<hi:
   t=(lo+hi)//2;b=a-t-29
   if b>=0 and 116*t<=b*b:lo=t
   else:hi=t
  caps.append(lo)
 bounds.append(np.array(caps))
shifts=np.array(list(itertools.product((-1,1),repeat=5)))
sizes=[0]*(1+Dmax)
def walk(k,dep):
 D=192*2**dep
 delta=(np.asarray(k)-vs*2**dep+D//2)%D-D//2
 score=6*(delta*delta).sum(1)-delta.sum(1)**2
 if (score<=bounds[dep]).any():
  sizes[dep]+=1;return dep
 if dep==Dmax:return None
 lev=0
 for c in (2*k+shifts):
  val=walk(c,dep+1)
  if val is None:return None
  lev=max(lev,val)
 return lev
p=Path('hint0/results.json')
d=json.loads(p.read_text());counts=[0]*(Dmax+2);bad=[]
for k in d['missing']:
 lev=walk(np.array(k),0);counts[Dmax+1 if lev is None else lev]+=1
 if lev is None:bad.append(k)
print('native-mirror survivors',d['counts'],'extra by minimum geometric subdivision depth',counts,'checked positive leaves incl partial trials',sizes)
Path('hint0/deeper.json').write_text(json.dumps(dict(counts=counts,uncovered=bad)))
