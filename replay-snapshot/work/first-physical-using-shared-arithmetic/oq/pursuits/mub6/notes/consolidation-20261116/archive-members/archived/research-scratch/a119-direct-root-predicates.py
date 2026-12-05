"""Exact experiment: replace phase proposals/trig rounding by P32+Lipschitz bounds.
This evaluates proposed root predicates, NOT Lean root semantics or full coverage.
All decisions use Fraction; decimals are display-only. No retained data is overwritten.
"""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import json
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local');A=W/'Sun2610-12180v1'
roots=[json.loads(s) for s in (A/'replay-complete-20261010/full/independent_roots.jsonl').read_text().splitlines()]
coeff=json.loads((A/'anc/source_neighborhood/inputs/data/input_certificate.json').read_text())['coefficient_enclosures']
Q=2**44;E=F(1,10**8);eps=F(1,10**6)
assert len(roots)==96 and len(coeff)==75
zero=(F(0),F(0))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def mul(x,y):
 p=[a*b for a in x for b in y];return min(p),max(p)
def scale(a,x):return mul((a,a),x)
def mag(x):return max(abs(x[0]),abs(x[1]))
def cmul(a,b):return sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))
sinco=[F((-1)**((n-1)//2),factorial(n)) if n%2 else F(0) for n in range(33)]
cosco=[F((-1)**(n//2),factorial(n)) if n%2==0 else F(0) for n in range(33)]
def polynomial(co,x):
 y=F(0)
 for c in reversed(co):y=y*x+c
 return y
cache={};results=[]
for rec in roots:
 domain=[tuple(F(x,Q) for x in z) for z in rec['domain']]
 center=[F(0)]+[(l+h)/2 for l,h in domain]
 radius=[F(0)]+[(h-l)/2 for l,h in domain]
 fc=[zero for _ in range(5)];jac=[[zero for _ in range(5)] for _ in range(5)]
 for n,row in enumerate(coeff):
  r,s,_gamma,relo,rehi,imlo,imhi=row;col=n//15
  angle=center[r]-center[s];assert abs(angle)<=7
  if angle not in cache:cache[angle]=(polynomial(cosco,angle),polynomial(sinco,angle))
  re,im=cache[angle]
  point=((re-E,re+E),(im-E,im+E));d=radius[r]+radius[s]+E
  extent=((re-d,re+d),(im-d,im+d))
  # For exact unit entries, the coefficient-product perturbation is <=2*eps.
  c=((F(relo,Q)-2*eps,F(rehi,Q)+2*eps),(F(imlo,Q)-2*eps,F(imhi,Q)+2*eps))
  fc[col]=add(fc[col],scale(F(2),cmul(c,point)[0]))
  imag=cmul(c,extent)[1]
  if r:jac[col][r-1]=sub(jac[col][r-1],scale(F(2),imag))
  if s:jac[col][s-1]=add(jac[col][s-1],scale(F(2),imag))
 M=[[F(x,Q) for x in row] for row in rec['preconditioner']]
 image=[];q=F(0)
 for row in range(5):
  translation=(center[row+1],center[row+1])
  for k in range(5):translation=sub(translation,scale(M[row][k],fc[k]))
  spread=F(0);rowsum=F(0)
  for col in range(5):
   er=(F(row==col),F(row==col))
   for k in range(5):er=sub(er,scale(M[row][k],jac[k][col]))
   bound=mag(er);rowsum+=bound;spread+=bound*radius[col+1]
  q=max(q,rowsum);image.append(add(translation,(-spread,spread)))
 margin=min(min(x[0]-d[0],d[1]-x[1]) for x,d in zip(image,domain))
 results.append({'label':rec['label'],'size':rec['size'],'q_exact':str(q),
  'q_display':float(q),'strict_image':margin>0,'contraction':q<1,
  'minimum_margin_exact':str(margin),'minimum_margin_display':float(margin)})
summary={}
for size in ['small','large']:
 items=[r for r in results if r['size']==size]
 summary[size]={'count':len(items),'contractions':sum(r['contraction'] for r in items),
  'strict_inclusions':sum(r['strict_image'] for r in items),
  'both':sum(r['strict_image'] and r['contraction'] for r in items),
  'max_q_display':max(r['q_display'] for r in items),
  'failed_labels':[r['label'] for r in items if not (r['strict_image'] and r['contraction'])]}
report={'scope':'Exact rational exploratory predicates using direct P32 and Lipschitz; not Lean source/Jacobian semantics or complete coverage.',
 'source_epsilon':str(eps),'analytic_phase_error':str(E),'summary':summary,'predicates':results}
with (W/'a119-direct-root-predicates.json').open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({'scope':report['scope'],'summary':summary},indent=2),flush=True)
