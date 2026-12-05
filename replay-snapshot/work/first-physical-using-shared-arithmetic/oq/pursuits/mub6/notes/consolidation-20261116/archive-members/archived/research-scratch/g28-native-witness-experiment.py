"""Exact numeric feasibility of the new proved operator; not a full cover or Lean data instance."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import importlib.util,json
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
P=W/'Sun2610-12180v1/anc/source_neighborhood/a119_source_independent.py'
spec=importlib.util.spec_from_file_location('a119_source_reviewed',P)
src=importlib.util.module_from_spec(spec);spec.loader.exec_module(src)
H,_,_=src.literal_source()
assert all(z*z.star()==1 for row in H for z in row)
assert src.product(src.adj(H),H)==src.identity(6,6)
brackets={1:src.sqrt_bracket(3),2:src.sqrt_bracket(91)}
scale=10**18
A=[]
for row in H:
 arr=[]
 for z in row:
  xy=[]
  for lo,hi in src.evaluate(z,brackets):
   mid=(lo+hi)/2; q=F((mid*scale).numerator//(mid*scale).denominator,scale)
   assert q-F(1,scale)<=lo<=hi<=q+F(1,scale)
   xy.append(q)
  arr.append(tuple(xy))
 A.append(arr)
eta=F(1,10**6)+F(2,10**18)
ep=eta+(1+eta)/10**8;ew=6*eta+5*(1+eta)/10**8
fr=ew*(12+ew);dc=2*(ew+(6+ew)*ep)

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def poly(x):
 term=(F(1),F(0));s=term
 for n in range(1,33):
  term=mul(term,(0,x));s=add(s,(term[0]/factorial(n),term[1]/factorial(n)))
 return s
rows=[json.loads(l) for l in (W/'Sun2610-12180v1/replay-complete-20261010/full/independent_roots.jsonl').read_text().splitlines()]
Q=2**44;cache={};outputs=[]
for rec in rows:
 m=tuple(F(lo+hi,2*Q) for lo,hi in rec['domain'])
 r=[F(hi-lo,2*Q) for lo,hi in rec['domain']]
 assert all(abs(t)<=7 for t in m)
 if m not in cache:
  phases=[poly(t) for t in m];f=[];C=[]
  for j in range(5):
   w=conj(A[0][j])
   for k in range(5):w=add(w,mul(conj(A[k+1][j]),phases[k]))
   f.append(w[0]**2+w[1]**2-6)
   C.append([2*mul(conj(w),mul(mul(conj(A[k+1][j]),(0,1)),phases[k]))[0] for k in range(5)])
  cache[m]=(f,C)
 f,C=cache[m];M=[[F(v,Q) for v in row] for row in rec['preconditioner']]
 D=[dc+2*sum(r)+12*rj for rj in r]
 E=[[abs(F(i==j)-sum(M[i][k]*C[k][j] for k in range(5)))+sum(abs(M[i][k])*D[j] for k in range(5)) for j in range(5)] for i in range(5)]
 q=max(sum(row) for row in E)
 center=[m[i]-sum(M[i][k]*f[k] for k in range(5)) for i in range(5)]
 radii=[sum(abs(M[i][k])*fr for k in range(5))+sum(E[i][j]*r[j] for j in range(5)) for i in range(5)]
 contained=all(m[i]-r[i]<center[i]-radii[i] and center[i]+radii[i]<m[i]+r[i] for i in range(5))
 outputs.append({'label':rec['label'],'size':rec['size'],'q':str(q),'q_below_one':q<1,'strict_containment':contained,
   'image_center':[str(t) for t in center],'image_radius':[str(t) for t in radii]})
summary={}
for kind in ('small','large'):
 data=[d for d in outputs if d['size']==kind]
 summary[kind]={'count':len(data),'q_below_one':sum(d['q_below_one'] for d in data),
 'strict_containment':sum(d['strict_containment'] for d in data),
 'max_q_display':float(max(F(d['q']) for d in data)),
 'failed_labels':[d['label'] for d in data if not(d['q_below_one'] and d['strict_containment'])]}
result={'scope':'Exact rational experiment of the new Lean-formulated witness on original proposed domains; not a Lean instance or full cover.',
 'eta':str(eta),'phase_error':str(ep),'wave_error':str(ew),'residual_error':str(fr),'jacobian_center_error':str(dc),
 'summary':summary,'records':outputs}
with (W/'g28-native-witness-experiment.json').open('x') as out:json.dump(result,out,indent=2)
print(json.dumps({'scope':result['scope'],'eta':result['eta'],'summary':summary},indent=2))
