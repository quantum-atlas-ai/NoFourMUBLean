from pathlib import Path
from fractions import Fraction as F
from mpmath import mp as m
import re
w=Path(__file__).resolve().parent.parent/'mub6-single-pursuit-20261203'
base=w/'QatlibOpenQuestions/OpenQuestions/MUB6'
kit=w/'pursuits/mub6/formalization/joint/MUB6Joint/Mixed/WholeBallBudgets'
def rationals(s):return [F(int(a),int(b)) for a,b in re.findall(r'\((-?\d+)\s*/\s*(\d+)\)',s)]
def val(f):return m.mpf(f.numerator)/f.denominator
def entries(xs,n):return m.matrix(n,n,lambda i,j:0) if not xs else m.matrix([xs[i:i+n] for i in range(0,n*n,n)])
def phase(xs):return [m.exp(1j*x) for x in xs]
def solve(idx):
    s=(base/'CenterAtlasBatch'/f'Record{idx}.lean').read_text()
    vector=lambda n:[val(x) for x in rationals(next(x for x in s.splitlines() if x.startswith('def '+n+' :')))]
    h,v,t=map(vector,('horizontalCenter','verticalCenter','horizontalTheta'))
    B=entries([1]*3+phase(h),3);C=entries([1]*3+phase(v),3).T
    E=entries([1,1,1,1,*phase(t[:2]),1,*phase(t[2:])],3)
    S=B.H;Y=S**-1;D=-C*E.H*Y
    H=m.matrix(6);H[:3,:3]=E;H[:3,3:]=B;H[3:,:3]=C;H[3:,3:]=D
    p=rationals((base/'FourierSeedEnclosures/Group00.lean').read_text().split('def seed'+str(idx)+' : Witness where\n  phases := ',1)[1].split('  frame := ',1)[0]);assert len(p)==36
    P=entries(list(map(val,p)),6)
    ph=m.matrix([[P[i,j]-P[i,0]-P[0,j]+P[0,0] for j in range(6)] for i in range(6)])
    r=m.matrix([[m.arg(H[i,j]*m.exp(-1j*ph[i,j])) for j in range(6)] for i in range(6)])
    def horizontal(A):
        return m.matrix([[A[i,j]-sum(A[i,k] for k in range(6))/6-sum(A[k,j] for k in range(6))/6+sum(A)/36 for j in range(6)] for i in range(6)])
    gap=val(rationals((kit/f'Seed{idx}.lean').read_text().split('  gapP := ',1)[1].splitlines()[0])[0])
    print(idx,'center chord',m.nstr(max(abs(H[i,j]-m.exp(1j*ph[i,j])) for i in range(6) for j in range(6)),8),'stored residue',m.nstr(m.norm(horizontal(ph)-P),8),'actual Frobenius gap',m.nstr(m.norm(horizontal(ph+r)-P),8),'published budget',m.nstr(gap,8),'max |Y|',m.nstr(max(abs(x) for x in Y),8))
if __name__=='__main__':
    m.dps=75
    for i in (2346,2569,2598,2634):solve(i)
