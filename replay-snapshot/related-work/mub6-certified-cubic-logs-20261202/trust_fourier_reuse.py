"""Search the exact source charts with the four-dimensional trust-region upper bound."""
import gzip
import json
from fractions import Fraction as F
from pathlib import Path
import sys
import numpy as np
from flint import fmpq_mat, fmpq
from check_fourier_seed_reuse import PI_LO, PI_HI, RHO
from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic


def hor(x):
    x=np.array(x).reshape(6,6,-1)
    return (x-x.sum(axis=0,keepdims=True)/6-x.sum(axis=1,keepdims=True)/6+x.sum(axis=(0,1),keepdims=True)/36).reshape(36,-1)


def center(s):
    p=np.array([float.fromhex(x) for x in s['P']]).reshape(6,6)
    d=p-p[:,0:1]-p[0:1,:]+p[0,0]
    k=np.rint(3*d/np.pi).astype(int)
    if np.max(abs(d-np.pi*k/3))>0.35:return
    res=k%6
    for cols in res:
        if list(sorted(cols))!=list(range(6)):continue
        rows=res[:,np.flatnonzero(cols==1)[0]]
        if list(sorted(rows))!=list(range(6)) or not np.array_equal(np.outer(rows,cols)%6,res):continue
        offset=hor(p-np.pi*k/3).ravel()
        if np.linalg.norm(offset)<=0.175:return rows.tolist(),cols.tolist(),((k-np.outer(rows,cols)%6)//6).ravel().tolist(),offset,k
        return


def optimum(A,offset):
    G=A.T@A
    b=A.T@offset
    eig,V=np.linalg.eigh(G); bb=(V.T@b)**2
    lo=eig.max(); hi=lo+max(1e-12, np.linalg.norm(b))
    for _ in range(90):
        m=(lo+hi)/2
        if m<=lo or m>=hi:break
        if sum(bb/(m-eig)**2)>1:lo=m
        else: hi=m
    mu=hi+max(1e-14,abs(hi)*1e-9)
    return mu,offset@offset+mu+sum(bb/(mu-eig))


def exact(s,k,mu):
    p=np.array(list(map(decode_dyadic,s['P'])),dtype=object).reshape(-1,1)
    r=decode_dyadic(s['r']);n=decode_dyadic(s['n']);B=RHO-n
    A=r*hor(np.array(list(map(decode_dyadic,s['U'])),dtype=object))
    G=A.T@A
    for pi in (PI_LO, PI_HI):
        v=hor(p-pi*np.array([F(int(x),3) for x in k.ravel()],dtype=object).reshape(-1,1)).ravel()
        b=A.T@v
        D=np.empty((5,5), dtype=object)
        for i in range(4):
            for j in range(4):D[i,j]=(mu if i==j else 0)-G[i,j]
            D[4,i]=D[i,4]=-b[i]
        D[4,4]=B**2-v@v-mu
        for m in range(1,6):
            det=fmpq_mat([[fmpq(F(q).numerator,F(q).denominator) for q in row] for row in D[:m,:m]]).det()
            if det<=0:return False
    return mu>=0 and B>=0


def main():
    seeds=read_atlas()
    basic={x['index'] for x in json.loads(gzip.decompress(Path(sys.argv[1]).read_bytes()))}
    out=[];rejected=[];combined=[]
    for i,s in enumerate(seeds):
        z=center(s)
        if z is None:continue
        a,b,w,c,k=z;r=float.fromhex(s['r']);n=float.fromhex(s['n'])
        A=r*hor([float.fromhex(x) for x in s['U']])
        mu,bound=optimum(A,c)
        radius=np.sqrt(bound)+n
        if radius>=0.175:rejected.append((i,radius));continue
        candidate=F(round(mu*2**60),2**60)
        if not exact(s,k,candidate):raise ValueError(('failed exact minors at',i))
        combined.append(i)
        if i not in basic:
            out.append(dict(index=i,rows=a,columns=b,winding=w,mu=str(candidate)))
    Path(sys.argv[2]).write_text(json.dumps(out,separators=(',',':'))+'\n')
    assert basic<=set(combined)
    print('certified exact',len(combined),'extra',len(out),[x['index'] for x in out])
    print('nearest rejected',[(i,float(v)) for i,v in sorted(rejected,key=lambda z:z[1])[:5]])


if __name__=='__main__':main()
