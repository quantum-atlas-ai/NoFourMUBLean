"""Look for complete source phase enclosures inside the certified 7/40 Fourier neighborhood."""
import gzip,json,sys
import numpy as np
from pathlib import Path
rows=json.load(gzip.open(sys.argv[1]))['seeds']; count={};near=[];fit=[]
twopi=2*np.pi
for i,s in enumerate(rows):
 p=np.array([float.fromhex(x) for x in s['P']]).reshape(6,6)
 d=p-p[:,0:1]-p[0:1,:]+p[0,0]
 # The dephasing rectangle has Euclidean norm two, so every point at F-distance <= r
 # must have each entry of its dephased matrix within 2r of a sixth-root angle.
 k=np.rint(6*d/twopi).astype(int)
 e=d-twopi*k/6
 if np.max(abs(e))>0.35:continue
 count['round']=1+count.get('round',0)
 tab=k%6
 for a in tab:
  if list(sorted(a))!=list(range(6)):continue
  b=tab[:,np.flatnonzero(a==1)[0]]
  if list(sorted(b))==list(range(6)) and np.array_equal(np.outer(b,a)%6,tab):break
 else:continue
 count['fourier']=1+count.get('fourier',0)
 # Project away the row and column gauge. All compatible integer lifts differ by gauge here
 # under the assumed 0.175 physical distance and the unique dephased rectangle assignment.
 hor=e-e.mean(axis=0)-e.mean(axis=1,keepdims=True)+e.mean()
 dist=float(np.linalg.norm(hor))
 if dist<=7/40:
  rad=float.fromhex(s['r']);U=np.array([float.fromhex(x) for x in s['U']]).reshape(36,4);n=float.fromhex(s['n'])
  margin=dist+rad*np.linalg.norm(U,ord=2)+n
  near.append((i,dist,margin))
  if margin<=7/40:fit.append((i,dist,margin))
print(count,len(near),len(fit),sorted(near,key=lambda x:x[1])[:16],flush=True)
