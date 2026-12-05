"""Read back SC175's exact Taylor, operator and Gershgorin data from the pinned Lean release."""
import ast,hashlib,json,re,subprocess
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
up=Path(__file__).resolve().parent.parent/'mub6-intake-20261201/no-four'
pin='827b48379bf52fc0272654afe54f682f7eb77036'
def src(m):
 return subprocess.check_output(['git','-C',up,'show',pin+':kernel_atlas/lean/KernelAtlas/X/SC175/'+m+'.lean'],text=True)
def field(s,n):return re.search(r'^  '+n+r' := (.+)$',s,re.M)[1]
def rational(x):
 ds=re.findall(r'-?\d+',x)
 return F(int(ds[0]),int(ds[1])) if len(ds)==2 else F(int(ds[0]))
sigma=src('Sigma');data=src('Data');tang=src('T2Data')
P=ast.literal_eval(field(sigma,'EPL'));assert len(P)==6 and all(len(r)==6 for r in P)
def factor(a,b):return f"'{int(a)}/{int(b or 1)}'"
pqfields=re.sub(r'\(\((-?\d+) : ℚ\) / (\d+)\)',lambda m:factor(*m.groups()),field(data,'PqL'))
pqfields=re.sub(r'\((-?\d+) : ℚ\)',lambda m:factor(m[1],1),pqfields)
Q=[[F(v) for v in row] for row in ast.literal_eval(pqfields)]
precision=int(field(sigma,'p'));order=int(field(sigma,'nT'));scale=2**precision;eps=rational(field(sigma,'epsP'))
def rd(x):r=x*scale+F(1,2);return r.numerator//r.denominator
for a in range(6):
 for b in range(6):
  x=-Q[a][b];u,v,A,B=F(1),F(0),F(0),F(0)
  for j in range(order):A,B,u,v=A+u,B+v,-v*x/(j+1),u*x/(j+1)
  assert (rd(A),rd(B))==P[a][b] and abs(x)/(order+1)<=F(1,2) and 2*abs(x)**order/factorial(order)+F(1,scale)<=eps
@lru_cache(None)
def w(a,b,c):
 u,v=P[a][c];x,y=P[b][c];return u*x+v*y,u*y-v*x
@lru_cache(None)
def cq(a,b,c,d):
 u,v=w(a,b,c);x,y=w(a,b,d);return F(u*x+v*y,scale**4)
omega=eps*(1+eps)+eps;gamma=omega*(1+omega)+omega
e0=rational(re.search(r'def e0q : ℚ := (.+)',sigma)[1]);sg=rational(re.search(r'def sigmaq : ℚ := (.+)',sigma)[1])
norm=F()
for a in range(6):
 for b in range(6):
  vals=[w(a,b,c) for c in range(6)]
  norm+=F((sum(u for u,_ in vals)-(6*scale**2 if a==b else 0))**2+sum(v for _,v in vals)**2,scale**4)
assert norm+1296*omega**2<=e0**2
L=ast.literal_eval(field(sigma,'Lrows'));assert len(L)==36 and all(len(v)==i+1 for i,v in enumerate(L))
den=2**int(field(sigma,'Lden')); shift=rational(field(sigma,'s'));cp=int(field(sigma,'cpen'))
assert sg*sg+36*gamma<=shift and sg>=0 and cp>=0
T=ast.literal_eval(field(tang,'TpL'));off=int(field(tang,'OT'));dt=int(field(tang,'DT'));assert len(T)==144
cells=[divmod(i,6) for i in range(36)]
def val(i,j):
 p,q=cells[i];u,v=cells[j]
 M=((sum(cq(p,b,q,v)+cq(b,p,q,v) for b in range(6)) if p==u else 0)-cq(p,u,q,v)-cq(u,p,q,v))/2
 A=F(int(p==u)+int(q==v))+F(sum((T[36*k+i]-off)*(T[36*k+j]-off) for k in range(4)),dt**2)
 G=F(sum(x*y for x,y in zip(L[i],L[j])),den**2)
 return M+cp*A-(shift if i==j else 0)-G
R=[[val(i,j) for j in range(36)] for i in range(36)]
gaps=[]
for i in range(36):
 rowgap=R[i][i]-sum(abs(R[i][j]) for j in range(36) if i!=j)
 colgap=R[i][i]-sum(abs(R[j][i]) for j in range(36) if i!=j)
 assert min(rowgap,colgap)>=0;gaps.append([str(rowgap),str(colgap)])
out={'upstream':pin,'original_sigma_sha256':hashlib.sha256(sigma.encode()).hexdigest(),'exact_taylor_grid':36,'operator_squares':36,
 'gershgorin_residual_entries':1296,'row_column_margins':gaps,'operator_square_slack':str(e0**2-norm-1296*omega**2)}
Path(__file__).with_name('independent-sc175-sigma-margins.json').write_text(json.dumps(out,indent=2)+'\n')
print('36/36 released Taylor cells, e0OK arithmetic, and 36/36 original row and column dominance checks passed with exact rational arithmetic; smallest dominance slack',float(min(F(a) for pair in gaps for a in pair)))
