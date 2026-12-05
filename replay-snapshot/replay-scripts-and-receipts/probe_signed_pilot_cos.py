"""Bound the two physical side signatures directly on each actual affine tube."""
import itertools, collections,json,gzip,math,sys
from pathlib import Path
import numpy as np
w=Path(sys.argv[1]);files=w/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz';d=json.load(gzip.open(files))['seeds']
perms=list(itertools.permutations(range(3)))
def sign(p):return (-1)**sum(i<j and p[i]>p[j] for i,j in itertools.product(range(3),repeat=2))
m=collections.Counter()
for p,a,b in itertools.product(perms,repeat=3):
 v=tuple(int(p[i]==j)+int(a[i]==j)+int(b[i]==j)-1 for i,j in itertools.product(range(3),repeat=2))
 m[v]+=sign(a)*sign(b)
m={v:c for v,c in m.items() if c};print('modes',len(m),'total weight',sum(abs(v) for v in m.values()),'central constant',m.get((0,)*9))
pool=set(m)|{tuple(-x for x in k) for k in m}
m={k:m.get(k,0)-m.get(tuple(-x for x in k),0) for k in sorted(pool) if k>tuple(-x for x in k) and m.get(k,0)!=m.get(tuple(-x for x in k),0)}
G=np.array(list(m));coeff=np.array(list(m.values()))
for i in (2346,2569,2598,2634):
 s=d[i];phase=np.array(list(map(float.fromhex,s['P']))).reshape(6,6)
 U=np.array(list(map(float.fromhex,s['U']))).reshape(36,4)
 r,n=map(float.fromhex,(s['r'],s['n']))
 for side in ('right','lower'):
  cells=[(a+3*(side=='lower'))*6+b+3*(side=='right') for a in range(3) for b in range(3)]
  p=phase.flatten()[cells];u=U[cells];coef=coeff*(1 if side=='right' else -1)
  ang=G@p;cn=coef*np.cos(ang);sn=coef*np.sin(ang);mid=sn.sum();g=cn@G;gU=g@u
  lengths=np.linalg.norm(G@u,axis=1)*r+np.linalg.norm(G,axis=1)*n
  l1=np.abs(G@u).sum(1)*r+np.abs(G).sum(1)*n
  print(i,side,'24 modes', 'termwise-2',round(mid-lengths.sum(),6), 'termwise-1',round(mid-l1.sum(),6),'coordinate grad-L1',round(np.sum(abs(gU))*r+np.sum(abs(g))*n,6),'allL1 2nd',round(.5*np.sum(l1**2),6), 'ambient',round(np.linalg.norm(g),5),'r',r)
  print(i,side,"termwise cosine L1",mid-np.dot(abs(cn),l1)-.5*np.dot(l1,l1),"L2",mid-np.dot(abs(cn),lengths)-.5*np.dot(lengths,lengths))
  penalty=r*np.linalg.norm(gU)+n*np.linalg.norm(g)
  err=0.5*np.sum(abs(coef)*lengths**2)
  print(i,side,'center',round(mid,6),'first',round(penalty,6),'second',round(err,6),'lower',round(mid-penalty-err,6),flush=True)
