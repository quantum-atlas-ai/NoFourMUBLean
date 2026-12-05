"""Independently enumerate possible centres and search a stronger sufficient condition."""
import contextlib
import io
with contextlib.redirect_stdout(io.StringIO()):
    from replay import *
rho=rad
records=[]
counts={}
def bump(k):
    counts[k]=1+counts.get(k,0)
def horizontal(a):
    row=[sum(a[i:i+6]) for i in range(0,36,6)]
    col=[sum(a[i::6]) for i in range(6)]
    total=sum(row)
    return [a[i]-(row[i//6]+col[i%6])/6+total/36 for i in range(36)]
def src_gram(u,lam):
    scale=max(x.denominator for x in [lam]+u)
    x=[int(q*scale) for q in u]
    l=int(lam*scale)
    G=[[(l*l if i==j else 0)-sum(x[z+i]*x[z+j] for z in range(0,144,4))
        for j in range(4)] for i in range(4)]
    return all(det(G,m)>0 for m in range(1,5))
known={x["index"] for x in witness}
for idx,s in enumerate(seeds):
    p=list(map(hexq,s["P"]))
    # Each anchor rectangle error is at most twice the Frobenius radius,
    # so its nearest multiple of pi/3 is unique even for this closed radius.
    k=[]
    for i in range(36):
        y=p[i]-p[i//6*6]-p[i%6]+p[0]
        v=round(3*y/lo)
        ev=[y-v*pi/3 for pi in (lo,hi)]
        assert abs(3*y/lo-3*y/hi)<F(1,100)
        if min(ev)>2*rho or max(ev)<-2*rho:
            break
        k.append(v)
    if len(k)!=36:
        bump("anchored_rectangle_excluded")
        continue
    Q=list(range(6)); perm=None
    for j in range(6):
        c=[v%6 for v in k[6*j:6*j+6]]
        if sorted(c)!=Q:continue
        a=[k[6*h+c.index(1)]%6 for h in Q]
        if sorted(a)==Q and all((k[h]-a[h//6]*c[h%6])%6==0 for h in range(36)):
            perm=(a,c)
            break
    if perm is None:
        bump("permutation_excluded")
        continue
    v0=horizontal(p)
    # Ensure integer lifts never enter an unintended binary floating operation.
    v1=horizontal([F(v,3) for v in k])
    c_top=sum(x*x for x in v1)
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    vertex=dot(v0,v1)/c_top if c_top else lo
    corner=max(lo,min(hi,vertex))
    centre=lambda pi:[a-pi*b for a,b in zip(v0,v1)]
    vlo,vhi,mid=(centre(pi) for pi in (lo,hi,corner))
    if dot(mid,mid)>rho**2:
        bump("centernorm_excluded")
        continue
    assert max(dot(vlo,vlo),dot(vhi,vhi))<=rho**2
    bump("possible_by_center")
    r,n,lam=(hexq(x) for x in (s["r"],s["n"],bounds["bounds"][idx][1]))
    if idx in known: continue
    u=list(map(hexq,s["U"]))
    a,c=perm
    per_source_budget=rho-lam*r-n
    assert per_source_budget<0 or dot(mid,mid)>per_source_budget**2
    print(idx, float(r), float(n),float(lam), float(dot(vlo,vlo))**.5, file=__import__("sys").stderr)
    b0=(rho-n)**2-max(dot(vlo,vlo),dot(vhi,vhi))-(r*lam)**2
    def inner_square(v):
        return sum(dot(v,u[i::4])**2 for i in range(4))
    c0=max(inner_square(vlo),inner_square(vhi))
    if min(r,n,lam,rho-n,b0)>0 and 4*r*r*c0<b0**2:
        assert src_gram(u,lam)
        records.append({"index":idx,"rows":a,"columns":c,
                        "winding":[(k[i]-a[i//6]*c[i%6]%6)//6 for i in range(36)],
                        "gap":str(b0**2-4*r*r*c0)})
        bump("quadratic_extra")
print(json.dumps({"counts":counts,"new":records},indent=2))
