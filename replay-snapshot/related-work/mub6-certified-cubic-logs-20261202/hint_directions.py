from pathlib import Path
exec(Path('kernel_leaf_mirror.py').read_text().split('out=Path(')[0])
import ktangent2l as kl
from itertools import product
rows=cd['R5'];par=cd['par'];tc=cd['tc'];t2=cd['t2']
def nodes(k,dep):
 out=[]
 for axis,ki in enumerate(k):
  n=rows[axis][ki//16]
  for d in range(3,dep,-1):n=n[2 if ki<n[0] else 3]
  out.append(n)
 return out
rng=np.random.default_rng(0x1946)
def normed(y):
 a=np.asarray(y,dtype=float).reshape(-1,6)
 return np.rint(a*511/np.maximum(np.abs(a).max(1),1e-40)[:,None]).astype(int)
def search(k,d):
 ts=nodes(k,d);D=kl.KT2.bin_data(par,tc,[cd['W0']]+[t[1] for t in ts]);N,y0,J,R,B=D
 w=kl.KT2.ls_direction(t2,d,y0,J,B)
 yf=np.array(y0,dtype=float);c=t2.lv[d]
 Jf=np.array(J,dtype=float); Rf=np.array(R,dtype=float); Bf=np.array(B,dtype=float)
 sp=np.array([kl.isqU(n)+t2.eZ for n in N],dtype=float)
 js=(Jf*Jf).sum(1)
 def val(y):
  a=np.abs(y);ym=a.max(1);y1=a.sum(1);ys=a*sp
  GJ=y@Jf;GR=y@Rf
  rhs=(float(c['kV'])*np.abs(GJ[:,1:]).sum(1)+float(c['kU'])*np.linalg.norm(y@Bf,axis=1)
       +float(c['kN'])*np.sqrt((y*y)@js)+np.minimum(float(c['kA'])*ym,float(c['kB'])*y1)
       +np.minimum(float(c['kG'])*np.sqrt((GR*GR+GJ*GJ).max(1)),float(c['kP'])*np.linalg.norm(ys,axis=1))
       +np.minimum(float(c['kC1'])*np.linalg.norm(ys,axis=1),float(c['kC2'])*ys.sum(1))
       +np.minimum(float(c['kD1'])*ys.max(1),float(c['kD2'])*ys.sum(1))+float(c['k1'])*y1)
  return (np.abs(y@yf)-t2.ke*y1)*float(2**64)/np.maximum(rhs,1e-100)
 start=[np.eye(6),normed(yf)]
 if w is not None:start.append(normed(w))
 # Null directions of four or five dominant physical derivative constraints
 from itertools import combinations
 wt=Jf[:,1:]*float(c['kV']); bt=Bf*float(c['kU'])
 mat=np.concatenate((wt,bt),axis=1)
 for sel in combinations(range(9),5):
  eig,U=np.linalg.eigh(mat[:,sel]@mat[:,sel].T)
  ix=U[:,:2]
  proj=ix.T@yf
  start.append(normed(ix@proj))
 cand=normed(np.concatenate(start))
 finest=0
 for step in (180,120,75,48,32,19,12,7,4,2,1):
  score=val(cand);ind=np.argsort(score)[::-1]; finest=max(finest,score[ind[0]])
  for n in ind[:10]:
   if score[n]<.999999:break
   enc=kl.encode_linear(cand[n].tolist())
   if kl.lin2(par,t2,d,enc,*D):return enc,score[n]
  yy=cand[ind[:6]];dr=step*rng.standard_normal((len(yy),80,6))
  cand=normed(np.concatenate([yy,(yy[:,None,:]+dr).reshape(-1,6),(yy[:,None,:]+step*np.vstack([np.eye(6),-np.eye(6),np.ones(6),-np.ones(6)])).reshape(-1,6)]))
 return 0,finest
if __name__=='__main__':
 from collections import Counter
 dat=json.loads(Path('hint0/results.json').read_text())
 good={};rest=[];by=Counter()
 for k in dat['missing']:
  for dep in range(4):
   h,v=search(k,dep)
   if h:
    good[tuple(k)]=(dep,h);by[dep]+=1;break
  else:rest.append(k)
 print('exact additional hinted exclusions',dict(by),'uncertified',len(rest),flush=True)
 Path('hint0/optimized.json').write_text(json.dumps(dict(removed=[[list(k),*v] for k,v in good.items()],remaining=rest)))
