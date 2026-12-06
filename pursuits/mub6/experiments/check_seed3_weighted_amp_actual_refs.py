"""Independent exact 2×2 amplitude checks from actual kernel-verified fine
center and W reference source, using every original readout and phasor index.
This is preflight, not Lean verification."""
import argparse, gzip, hashlib, itertools, json, re
from fractions import Fraction as F
from pathlib import Path

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def matrix_from_lean(p, name, m, n):
    s=p.read_text()
    v=s.split('def '+name+' :',1)[1].split(':=',1)[1].split('\ndef ',1)[0]
    vals=list(map(int,re.findall(r'-?\d+',v)))
    assert len(vals)==m*n,(name,len(vals))
    return [vals[i*n:(i+1)*n] for i in range(m)]

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],a[1])
def mul(a,b): return (a[0]*b[0],abs(a[0])*b[1]+abs(b[0])*a[1]+a[1]*b[1])
def cprod(a,b):
    return (add(mul(a[0],b[0]),neg(mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0])))
def check(a,b,c):
    A=sum((abs(x)+r)**2 for x,r in a)
    C=sum((abs(x)+r)**2 for x,r in b)
    cross=(F(0),F(0))
    for x,y in zip(a,b):cross=add(cross,mul(x,y))
    B=abs(cross[0])+cross[1]
    q=c*c
    return c>=0 and A<=q and C<=q and B*B<=(q-A)*(q-C), (q-A)*(q-C)-B*B

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('base',type=Path);ap.add_argument('out',type=Path);a=ap.parse_args()
    b=a.base;fine=b/'seed3-fine-center-candidate/FineCenter.lean';w=b/'seed3-fine-center-candidate/FineJacobian.lean'
    plan=b/'seed3-weighted-physical-targets-plan.json.gz'
    reH=matrix_from_lean(fine,'fineRe',6,6);imH=matrix_from_lean(fine,'fineIm',6,6);W=matrix_from_lean(w,'wNum',21,30)
    H=[[( (F(reH[i][j],2**80),F(1,2**70)),(F(imH[i][j],2**80),F(1,2**70)) ) for j in range(6)]for i in range(6)]
    pairs=list(itertools.combinations(range(6),2))
    Z=[cprod(H[i][k],(H[j][k][0],neg(H[j][k][1])))for i,j in pairs for k in range(6)]
    x=json.load(gzip.open(plan,'rt'));rec=[]
    for g in x['groups']:
        # Readout is exactly the numerator/denominator emitted into Lean.
        f=b/'seed3-weighted-targets-candidate/numeric'/f"G{g['group']:02}Readout.lean"
        nums=matrix_from_lean(f,'cNum',4,21)
        den=int(re.search(r'def cDen : ℤ := (\d+)',f.read_text())[1])
        assert nums==g['C']['numerator'] and den==g['C']['denominator']
        C=[[F(n,den)for n in row]for row in nums]
        cf=F(g['C_frob']);assert sum(v*v for row in C for v in row)<=cf*cf
        wc=[[sum(C[i][k]*F(W[k][j],2**50)for k in range(21))for j in range(30)]for i in range(4)]
        rad=cf/10**9; margins=[];negative=0
        for n,(zr,zi) in enumerate(Z):
            p=n//6
            a0=[];a1=[]
            for i in range(4):
                u=(wc[i][p],rad);v=(wc[i][15+p],rad)
                a0.append(add(mul(u,zr),mul(v,zi)))
                a1.append(add(mul(v,zr),neg(mul(u,zi))))
            c=F(g['amp'][n]);ok,margin=check(a0,a1,c)
            assert ok,(g['group'],n)
            margins.append(margin)
            if not check(a0,a1,F(0))[0]:negative+=1
        rec.append({'group':g['group'],'checks':90,'negative_zero_bound_rejected':negative,
                    'minimum_gram_determinant_margin':str(min(margins)),'readout_source_sha256':sha(f)})
    result={'scope':'independent exact arithmetic against actual fineRe/fineIm, wNum and emitted C readout, NOT Lean proof',
            'fine_center_source_sha256':sha(fine),'fine_w_source_sha256':sha(w),'plan_sha256':sha(plan),
            'groups':rec,'checks':sum(g['checks']for g in rec),'negative_zero_bounds_rejected':sum(g['negative_zero_bound_rejected']for g in rec)}
    a.out.write_text(json.dumps(result,indent=2)+'\n')
    print(result['checks'],'original monomials across',len(rec),'groups; negative controls',result['negative_zero_bounds_rejected'])
if __name__=='__main__':main()
