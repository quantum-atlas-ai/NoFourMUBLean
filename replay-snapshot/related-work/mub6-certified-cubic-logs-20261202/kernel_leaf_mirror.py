import gzip,json,sys,time,hashlib,math
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
root=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201/no-four'); oq=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203')/'pursuits/mub6'
sys.path.insert(0,str(root/'kernel_atlas/generators'))
import seed_stagec as g
from ktangent2l import run
from klabels import defect
with gzip.open(oq/'sources/no-four-mubs/seed_atlas_certificate.json.gz') as f:s=json.load(f)['seeds'][0]
with gzip.open(oq/'notes/seed0-stagec-geometry.json.gz') as f:geo=json.load(f)
def dy(x):return Q.from_float(float.fromhex(x))
P=[dy(x) for x in s['P']];U=[dy(x) for x in s['U']]
dt=max(x.denominator for x in U)
assert all(dt%x.denominator==0 for x in U)
# The exact frame might need more than the nominal 60 fixed-point bits.
g.DT=dt
srcp=[P[i:i+6] for i in range(0,36,6)]
T=[[[int(U[4*(6*j+i)+k]*dt) for i in range(6)] for j in range(6)] for k in range(4)]
eps=Q(895,10**19)
args=geo['args_hex']
rads={k:2*g.KB.PI_HI*(dy(args[key])+(0 if k=='rH' else eps)) for k,key in [('rH','rH'),('n','nN'),('rcol','rcol'),('rF','rF')]}
cd=g.checker_data({'Prad':srcp,'That':T,'rads':rads})
print('table',dt,cd['par'].p,cd['par'].q,flush=True)
out=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-logs-20261202')/'hint0'
out.mkdir(exist_ok=True)
g.write_data(str(out),'NoFourMUBs.KernelAtlas.Seed0Check','exact released seed 0',cd,srcp)
g.write_t2data(str(out),'NoFourMUBs.KernelAtlas.Seed0Check','exact released seed 0',cd)
def unpack(u):return tuple((u//192**j)%192 for j in range(5))
owners={unpack(u):lab for u,lab in geo['terminal_bins']}
labels=[(unpack(w),Q(n,d),m) for w,n,d,m in geo['labels']]
# The maxScore inequality has already been audited for every recorded label in OQ.
centers=np.array([w for w,s,m in labels]); caps=np.array([m for w,s,m in labels])
stats={}; counts=[0,0,0]; missing=[]; cached={}
def end(acc,ts):
 k=tuple(t[0] for t in ts)
 if k in owners:
  counts[0]+=1
  return True
 diff=(np.asarray(k)-centers+96)%192-96
 hits=np.flatnonzero(6*(diff*diff).sum(1)-diff.sum(1)**2<=caps)
 if len(hits):
  counts[1]+=1
  cached[k]=int(hits[0]);return True
 counts[2]+=1;missing.append(k);return False
start=time.monotonic()
for a in range(12):
 for b in range(12):
  ok,_,hints=run(cd['par'],cd['tc'],cd['t2'],cd['W0'],cd['R5'],end,stats,only=(a,b))
  (out/f'h{a:02}_{b:02}.json').write_text(json.dumps(hints[a,b],separators=(',',':')))
 print(a,counts,round(time.monotonic()-start,1),flush=True)
print('counts',counts,'stats',sorted(stats.items()),'missing',missing[:12])
(out/'results.json').write_text(json.dumps(dict(counts=counts,missing=missing,extra=[[list(k),v] for k,v in cached.items()])))
