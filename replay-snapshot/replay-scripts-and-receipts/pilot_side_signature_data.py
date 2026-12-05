"""Construct the signed 24-term Fourier expansion of the two side signatures on the four original tubes."""
import collections,gzip,hashlib,itertools,json,sys
from pathlib import Path
from fractions import Fraction as Q
w,t=map(Path,sys.argv[1:3]);out=t/'pilot-signed-physical';oq=out/'MUB6Joint/SideSigns';oq.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(w/'pursuits/mub6/experiments'));from export_atlas_center_trig import trace,D,rounded,pair
source=w/'pursuits/mub6/sources/no-four-mubs/seed_atlas_certificate.json.gz';sha=hashlib.sha256(source.read_bytes()).hexdigest();assert sha=='33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf'
rows=json.load(gzip.open(source))['seeds'];perms=list(itertools.permutations(range(3)));sgn=lambda p:(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
m=collections.Counter()
for p,a,b in itertools.product(perms,repeat=3):
 m[tuple(int(p[i]==j)+int(a[i]==j)+int(b[i]==j)-1 for i in range(3) for j in range(3))]+=sgn(a)*sgn(b)
pool=set(m)|{tuple(-x for x in k) for k in m};modes=[]
for k in sorted(pool):
 minus=tuple(-x for x in k);c=m[k]-m[minus]
 if k<=minus or c==0:continue
 assert abs(c)==1
 modes.append([c*x for x in k])
assert len(modes)==24
for g in modes:assert all(sum(g[i*3+j] for j in range(3))==sum(g[j*3+i] for j in range(3))==0 for i in range(3))
rat=lambda q:str(q.numerator) if q.denominator==1 else f'({q.numerator}/{q.denominator})'
vec=lambda xs:'!['+', '.join(map(str,xs))+']'
mode4=[[g[h] for h in [4,5,7,8]] for g in modes];tuples=lambda xs:'('+', '.join(str(z) for z in xs)+')'
records={};scale=2**16;eps=Q(1,scale);audit=[]
for n in [2346,2569,2598,2634]:
 row=rows[n];dec=lambda s:Q.from_float(float.fromhex(s));P=list(map(dec,row['P']));U=list(map(dec,row['U']));r=dec(row['r']);normal=dec(row['n'])
 for low in (False,True):
  side='Lower' if low else 'Right';tag=f'Seed{n}{side}';sign=-1 if low else 1;cells=[(a+3*low)*6+b+3*(not low) for a in range(3) for b in range(3)]
  sn=[];cs=[];B=[];R=[r]*4+[normal]*9;data=[]
  for j,g in enumerate(modes):
   center=sum(sign*g[k]*P[ix] for k,ix in enumerate(cells));coeff=[sum(sign*g[k]*U[4*ix+h] for k,ix in enumerate(cells)) for h in range(4)]+[Q(sign*z) for z in g];B.append(coeff)
   first,checks=trace(center);co,si=checks[-1];cv=Q(rounded(Q(co*scale,D)),scale);sv=Q(rounded(Q(si*scale,D)),scale);assert all(abs(Q(e,D)-v)+Q(1,2**241)<=eps for e,v in [(co,cv),(si,sv)])
   cs.append(cv);sn.append(sv);data.append({'a':rat(center),'S':rat(sv),'C':rat(cv),'coeff':[rat(v) for v in coeff], 'trace_sha256':hashlib.sha256(str([first,checks]).encode()).hexdigest()})
   lines=['import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrigTrace','import Lean.Util.CollectAxioms','','set_option autoImplicit false','set_option maxRecDepth 32000','set_option maxHeartbeats 0',f'namespace MUB6Joint.SideSigns.{tag}', 'open QatlibOpenQuestions.MUB6.SeedAtlas.Trig','',f'def trace{j:02} : Witness where',f'  angle := {rat(center)}',f'  first := {pair(first)}','  checkpoints := ['+', '.join(pair(v) for v in checks)+']',f'  endpoint := {pair(checks[-1])}',f'theorem trace{j:02}_checked : (trace{j:02}).check = true := by decide +kernel',f'end MUB6Joint.SideSigns.{tag}','']
   k=oq/tag; k.mkdir(exist_ok=True);(k/f'Trig{j:02}.lean').write_text('\n'.join(lines))
  d=[sum(abs(x)*z for x,z in zip(v,R)) for v in B];assert max(d)<1
  gradient=[sum(cs[i]*B[i][j] for i in range(24)) for j in range(13)]
  lower=sum(sn)-sum(abs(x)*z for x,z in zip(gradient,R))-sum(v*v+eps*(1+v) for v in d)
  assert lower>Q(1,20),(tag,float(lower))
  records[tag]={'absolute_center_error':rat(eps),'integer_dot_keys':data,'r':rat(r),'normal':rat(normal),'delta_box_max':rat(max(d)),'oriented_lower':rat(lower)}
  audit.append((tag,float(lower)))
(out/'original-sign-data.json').write_text(json.dumps({'atlas_sha256':sha,'modes9':modes,'modes4':mode4,'charts':records},indent=2)+'\n')
print('Eight strict lower bounds with exact rational arithmetic, epsilon=1/65536, |t|≤1 and remainder ≤d².',audit)
