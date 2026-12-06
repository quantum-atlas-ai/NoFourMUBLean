"""Screen (not certify) source tube reuse candidates at the exact published seed indices."""
from pathlib import Path
import argparse,json,hashlib,gzip
import numpy as np
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--atlas',type=Path,default=Path(__file__).resolve().parents[1]/'sources/no-four-mubs/seed_atlas_certificate.json.gz')
parser.add_argument('--source',type=int,nargs='+',default=[0,1])
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
p=args.atlas
assert hashlib.sha256(p.read_bytes()).hexdigest()=='33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf'
seeds=json.loads(gzip.decompress(p.read_bytes()))['seeds']
P=np.array([[float.fromhex(y) for y in x['P']] for x in seeds]).reshape(-1,6,6)
U=np.array([[float.fromhex(y) for y in x['U']] for x in seeds]).reshape(-1,6,6,4)
radius=np.array([float.fromhex(x['r']) for x in seeds])
normal=np.array([float.fromhex(x['n']) for x in seeds])
def hor(x):
 return x-x.mean(0,keepdims=True)-x.mean(1,keepdims=True)+x.mean((0,1),keepdims=True)
records={}
for s in args.source:
 if not 0<=s<len(seeds):raise ValueError(f"source index {s} out of range")
 source=hor(U[s]).reshape(36,4);inv=np.linalg.pinv(source);seen=[];near=[]
 for i in range(len(seeds)):
  if i==s:continue
  if normal[i]>=normal[s]:continue
  d=P[i]-P[s];dephased=d-d[:,0:1]-d[0:1,:]+d[0,0]
  winding=np.rint(dephased/(2*np.pi))
  offset=hor(d-2*np.pi*winding).ravel()
  b=inv@offset;target=hor(U[i]).reshape(36,4);A=inv@target
  rad=np.linalg.norm(b)+np.linalg.norm(A,ord=2)*radius[i]
  res=np.linalg.norm(offset-source@b)+np.linalg.norm(target-source@A,ord=2)*radius[i]+normal[i]
  score=max(rad/radius[s],res/normal[s]);near.append((float(score),i))
  if rad<radius[s] and res<normal[s]:
   seen.append(dict(target=i,rad=float(rad),res=float(res),b=b.tolist(),A=A.tolist(),winding=winding.astype(int).ravel().tolist()))
 records[str(s)]={'source_radius':float(radius[s]),'source_normal':float(normal[s]),'numeric_candidates':seen,'closest_scores':sorted(near)[:10]}
 print(s,'candidates',len(seen),'closest',sorted(near)[:4],flush=True)
args.output.write_text(json.dumps({'scope':'Floating-point heuristic only, identity row/column ordering, nearest dephased winding and least-squares affine map. A failed screen is not a non-containment theorem.', 'sources':records},indent=2)+'\n')
