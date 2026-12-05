from pathlib import Path
import sys,gzip,json
r=Path('no-four/proof/seed_atlas')
sys.path.insert(0,str((r/'cert').resolve()))
import edgecert as ec, tmarb as tm, numpy as np
from flint import arb, ctx
with gzip.open(r/'results/seed_atlas_certificate.json.gz') as f:
 e=json.load(f)['edge'][0]
b=ec.EdgeBall(e)
print('edge',b.r,b.k,flush=True)
g=ec.GraphData(e['graph'])
v=ec.certify_edge_wholeball(b,e,g);print('whole',v['ok'],v.get('f6'),str(v.get('graph',{}))[:240],v.get('reason'),flush=True)
i=(7,7,7,7);k=b.k
wc=np.array([[b.r_a*(2*t+1-n)/n for t,n in zip(i,k)]],dtype=object)
h=np.array([[b.r_a/n for n in k]],dtype=object)
wcf=np.array([[b.r*(2*t+1-n)/n for t,n in zip(i,k)]])
t=ec.EdgeTubes(b.r,b.k);t.idx.append(i)
ec.edge_box_Q(b,wc,h,wcf,t);t.finish()
print('grid',ec.f6_in_edge(t), [float(t.rho[s][0]) for s in 'hv'], flush=True)
for s in 'hv':
 c,g,q=[t.pred[s][m][0] for m in range(3)]
 off=np.asarray([-wc[0,k] for k in range(4)])
 for a in range(7):
  x=arb(float(c[a]))+sum((arb(float(g[a,k]))*off[k] for k in range(4)),arb(0))+sum((arb(float(q[a,m]))*off[k]*off[l] for m,(k,l) in enumerate(tm.MONO)),arb(0))
  print(s,a,x, flush=True)
