import itertools,math,sys,json,hashlib
from fractions import Fraction as Q
from pathlib import Path
from flint import fmpz_poly
from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from check_seed0_full_radius_strictness import source_polynomial
import kbins

D=9**4; X=fmpz_poly([0,1]); mod=X**D-1
def M(x,y): return (x*y)%mod
def star(f):
    coeff=list(f.coeffs())+[0]*(D-len(f))
    return fmpz_poly([coeff[0],*reversed(coeff[1:])])
p=[X**(9**i) for i in range(4)];a,b,c,d=p
s=-(1+a+b);t=-(1+c+d);rho=-(1+M(c,star(a))+M(d,star(b)))
x,y,z=(M(v,star(v)) for v in [s,t,rho]);q=x+y+z;j=M(M(s,rho),star(t));j+=star(j)
g=27-3*q+j;e=9-q+j;chi=M(x,y)+M(x,z)+M(y,z)-M(M(x,y),z)-M(q-9,q-18)+M(q-15,j)
result=4*M(M(g,g),e)-M(chi,chi)
tab={}
for n in itertools.product(range(-4,5),repeat=4):
    value=int(result[sum(t*9**i for i,t in enumerate(n)) % D])
    if value:tab[n]=value
assert tab==source_polynomial()
print('All',len(tab),'Laurent coefficients agree with cyclic integer polynomial multiplication.',flush=True)
rows=read_atlas()
sc=2**50; bound=2**40; eps=Q(1,2**29)
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def upper(q):
    x=math.isqrt((q.numerator*bound**2)//q.denominator)
    return x+(x*x*q.denominator<q.numerator*bound**2)
def run(i):
    row=rows[i];cs=[]
    for t in row['theta0']:
        x=decode_dyadic(t)
        z=kbins.cis_round(x,34,26);cs.append(tuple(Q(a,2**34) for a in z))
    r=decode_dyadic(row['r'])
    B=[decode_dyadic(x)*r for x in row['Mth']]
    denom=max(x.denominator for x in B)
    v=[int(x*denom) for x in B]
    modes=[(k,c if not any(k) else 2*c) for k,c in tab.items() if k>=tuple(-x for x in k)]
    terms=[];tail=0
    for k,c in modes:
        z=(Q(1),Q(0))
        for j,n in enumerate(k):
            t=cs[j][0],cs[j][1] if n>=0 else -cs[j][1]
            for _ in range(abs(n)):z=mul(z,t)
        re,im=(math.floor(t*sc+Q(1,2)) for t in z)
        direction=tuple(sum(k[j]*v[4*j+h] for j in range(4)) for h in range(4))
        rad=upper(Q(sum(a*a for a in direction),denom**2))
        tail+=abs(c)*rad**5
        terms.append((c*re,c*im,direction))
    center=sum(x[0] for x in terms);parts=[]
    for k in range(1,5):
        sq=0
        for indices in itertools.combinations_with_replacement(range(4),k):
            moment=sum(t[k%2]*math.prod(t[2][j] for j in indices) for t in terms)
            sq+=moment**2*(math.factorial(k)//math.prod(math.factorial(indices.count(j)) for j in range(4)))
        parts.append(upper(Q(sq,(sc*denom**k*math.factorial(k))**2)))
    lo=Q(center,sc)-Q(sum(parts),bound)-(1+eps)*Q(tail,120*bound**5)-5038848*eps
    assert lo>Q(1,2)
    return [i,center,parts,tail,lo.numerator,lo.denominator]
for i in [0,410,668,2050,2728,2774]:
    got=run(i)
    from check_atlas_strictness import setup,check
    center,terms,tail,lo=check(rows[i],*setup())
    assert got==[i,center,terms,tail,lo.numerator,lo.denominator]
    print('direct tensor',i, float(lo),flush=True)
