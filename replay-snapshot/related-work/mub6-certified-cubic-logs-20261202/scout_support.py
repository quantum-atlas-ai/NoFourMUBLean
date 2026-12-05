from pathlib import Path
import hashlib, json, sys, subprocess, math
from fractions import Fraction as F
d=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203')
src=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-intake-20261201/no-four')
sys.path.insert(0,str(d/'pursuits/mub6/experiments'))
from check_seed0_first_order_pair import inputs
from export_first_hc1_input_check import released_centers, released_record_inputs
from check_atlas_tangent_norms import read_atlas,CERT_DIR,UPSTREAM
from check_seed_atlas_cap_rows import decode_dyadic
assert subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip()==UPSTREAM
subprocess.run(['git','-C',str(src),'diff','--quiet','HEAD','--',str(CERT_DIR),'proof/atlas/stagec.py'],check=True)
sys.path.insert(0,str(src/CERT_DIR))
import seedcert,stagec
import numpy as np
from math import isqrt
record=read_atlas()[0]
args=seedcert.stage_c_args(seedcert.Ball(record));Pc=args['P'];T=args['T'];r=args['rcol'];R=args['rF'];rH=args['rH'];nN=args['nN']
K=stagec.opnorm_bound(Pc); eP=stagec.cis_centre(Pc)
g,table=inputs()
table=np.array(table,dtype=np.int64)
c=np.array([(p*576+F(1,2))//1 for p in released_centers(record['P'])],dtype=np.int64).reshape(6,6)
trace={};results=[]
for level in (12,24,48,96):
 if level==12:
  coord=(np.arange(level)+0.5)/level
  raw=np.stack(np.meshgrid(*([coord]*5),indexing='ij'),axis=-1).reshape(-1,5)
 else:
  off=(np.arange(2)+0.5)/level-0.5/(level//2)
  shifts=np.stack(np.meshgrid(*([off]*5),indexing='ij'),axis=-1).reshape(-1,5)
  raw=(kept[:,None,:]+shifts[None,:,:]).reshape(-1,5)
 keptChunks=[]; single=0;digit_rej=0;both=0; intersectSingle=0;support_only=direct_overlap=0; support_source=0
 delta=F(44,7)*(F(5,2*level)+F(49,20)*decode_dyadic(g['args_hex']['rcol']))+F(33,1000)
 lo=math.floor(10**8*(F(2449,1000)-delta));hi=math.ceil(10**8*(F(49,20)+delta))
 for n in range(0,len(raw),4096):
  X=raw[n:n+4096];b=len(X)
  ticks=np.concatenate([np.zeros((b,1),dtype=np.int64),3*stagec._toint(X)],axis=1)
  atoms=table[(ticks[:,:,None]-c[None,:,:])%576]; z=atoms.sum(axis=1)
  z2=(z*z).sum(axis=-1)
  fl=((z2<lo*lo)|(z2>hi*hi)).any(axis=1)
  zs=z.astype(float)/1e8; pts=atoms.astype(float)/1e8; norm=np.sqrt((zs*zs).sum(axis=2)); loMag=np.maximum(0,norm-13e-8); hiMag=norm+13e-8
  gy=np.sqrt(((np.abs(zs[:,None,:,0]*pts[:,:,:,1]-zs[:,None,:,1]*pts[:,:,:,0])+25e-8)**2).sum(axis=1))+1e-8
  theta=2*math.pi*(math.sqrt(29/6)/(2*level)+r+math.sqrt(6)/1152)+1e-8
  err=2*gy*theta+(6+hiMag)*theta*theta
  extra=((err+1e-7<6-hiMag*hiMag)|(err+1e-7<loMag*loMag-6)).any(axis=1)
  support_only+=int((extra&~fl).sum())
  digit_rej+=int(fl.sum())
  after=stagec.single_tests(X,Pc,r,level,K,eP,R)
  intersectSingle+=int((fl&after).sum())
  single+=int(after.sum()); ik=np.flatnonzero(after)
  X2=X[ik]; end=stagec.tangent_tests(X2,Pc,r,level,K,eP,R,T,rH,nN)
  keptChunks.append(X2[end]);both+=int(fl[ik[end]].sum());support_source+=int(extra[ik[end]].sum())
 kept=np.concatenate(keptChunks)
 stagec._trace_bins(trace,kept)
 results.append([level,len(raw),digit_rej,len(raw)-digit_rej,single,len(kept),intersectSingle,both,lo,hi,support_only,support_source])
 print(results[-1],flush=True)
assert trace['bins']==g['trace']['bins'] and trace['bins_sha']==g['trace']['bins_sha'],(trace,g['trace'])
print('source verified',trace, 'K',K,flush=True)
