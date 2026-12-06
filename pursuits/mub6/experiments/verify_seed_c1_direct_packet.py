"""Independent rational verification of a candidate direct-C1 packet and source inputs.

This checker deliberately does not import the packet generator or NumPy. It
checks the finite arithmetic and source bindings, NOT the actual analytic
center boxes or a Lean proof. A well-formed packet can fail the direct scalar
test; that failure is verified rather than treated as a malformed packet.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import hashlib
import gzip
import json

ATLAS_SHA = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
BASIS_SHA = "a201d41d0579d79b6f67077b8b2222878a3f54cc781395feb29b7449e7c29cd3"
FRAME = 1+F(1,10**10)
PAIRS = tuple(combinations(range(6),2))


def need(ok, label):
    if not ok:
        raise ValueError(label)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def table(data,m,n,label):
    need(isinstance(data,list) and len(data)==m,label)
    need(all(isinstance(r,list) and len(r)==n for r in data),label)
    need(all(type(x) is int for r in data for x in r),label+" integer entries")
    return data


def rat_table(data,m,n,label):
    need(isinstance(data,list) and len(data)==m,label)
    need(all(isinstance(r,list) and len(r)==n for r in data),label)
    return [[F(v) for v in r]for r in data]


def binary64(s): return F.from_float(float.fromhex(s))


def check_ldl(block, matrix, bound, lower, name):
    n=len(matrix[0])
    L=rat_table(block["lower"],n,n,name+" lower")
    d=list(map(F,block["pivots"]))
    need(len(d)==n and all(v>0 for v in d),name+" positive pivots")
    need(all(L[i][i]==1 and all(L[i][j]==0 for j in range(i+1,n)) for i in range(n)),
         name+" lower-triangular witness")
    for i,j in product(range(n),repeat=2):
        v=sum(row[i]*row[j] for row in matrix)-(bound**2 if i==j else 0)
        if not lower:v=-v
        need(v==sum(L[i][k]*L[j][k]*d[k] for k in range(n)),name+" LDL equality")


def verify(packet,bundle,basis,atlas):
    need(packet["schema_version"]==1,"schema version")
    seed=packet["seed"]
    need(type(seed) is int and seed==bundle["seed"] and 0<=seed<2775,"seed index")
    row=atlas["seeds"][seed]
    need(bundle["atlas_sha256"]==ATLAS_SHA,"bundle atlas")
    need(bundle["center"]["seed_index"]==seed and bundle["center"]["source_atlas_sha256"]==ATLAS_SHA,
         "bundle center")
    dat=packet["data"]
    D=dat["den"];need(type(D)is int and D>0,"physical common denominator")
    Ui=table(dat["u_num"],36,4,"tangent");Hi=table(dat["h_num"],36,16,"Hessian")
    Wm=table(dat["weight_num"],30,6,"first weights")
    Sm=table(dat["second_num"],30,6,"second weights")
    Rm=table(dat["radius_num"],30,6,"product-box widths")
    U=[[F(v,D)for v in row]for row in Ui];H=[[F(v,D)for v in row]for row in Hi]
    # Reconstruct the published horizontal frame directly from the pinned
    # dyadic basis and the dephased interior coordinate indicators.
    cells=tuple(product(range(6),repeat=2))
    seedcells=tuple(product((1,2),repeat=2))
    free=tuple(map(tuple,basis["free_indices"]))
    need(free==tuple(c for c in product(range(1,6),repeat=2) if c not in seedcells),"free indices")
    def basis_entry(p,a):
        return (F(p[0]==a[0])-F(1,6))*(F(p[1]==a[1])-F(1,6))
    T=[[binary64(v)for v in row]for row in basis["T_hex"]]
    X=[[sum(basis_entry(p,free[k])*T[k][j] for k in range(21))for j in range(21)]for p in cells]
    M=[binary64(x) for x in row["Mth"]]
    Z=[[F(v,bundle["tangent"]["denominator"]) for v in r]
       for r in bundle["tangent"]["normal_tangent"]]
    Hn=[[F(v,bundle["tangent"]["denominator"]) for v in r]
        for r in bundle["tangent"]["normal_hessian"]]
    for i,p in enumerate(cells):
        for j in range(4):
            actual=sum(basis_entry(p,a)*M[4*k+j] for k,a in enumerate(seedcells))
            actual+=sum(X[i][k]*Z[k][j] for k in range(21))
            need(U[i][j]==actual,"source tangent binding")
        for j in range(16):
            need(H[i][j]==sum(X[i][k]*Hn[k][j] for k in range(21)),"source Hessian binding")
    center=bundle["completion"];scale=center["scale"]
    need(scale==2**31,"center scale")
    hs=center["completion"]
    jacref=[[F(v,4096) for v in r] for r in bundle["gram"]["reference_scaled_4096"]]
    jsq=F(0);tsq=F(0);hsq=F(0);jmax=F(0);errors=[]
    cubic=packet["cubic"];Q=cubic["scale"];C=table(cubic["rounded"],30,64,"rounded cubic")
    fac=table(cubic["factor"],30,30,"Gram factor")
    need(Q==2**20 and cubic["denominator"]==2**62*D**3,"cubic scales")
    denom=cubic["denominator"]
    for i in range(30):
        a,b=PAIRS[i%15]
        for k in range(6):
            x,y=hs[a][k];z,t=hs[b][k]
            re=x*z+y*t;im=y*z-x*t
            need(Wm[i][k]==(-im if i<15 else re),"first weight binding")
            need(Sm[i][k]==(-re if i<15 else -im),"second weight binding")
            need(Rm[i][k]==abs(x)+abs(y)+abs(z)+abs(t)+2**14,"radius binding")
        w=[F(v,2**62)for v in Wm[i]];s=[F(v,2**62)for v in Sm[i]]
        rad=[F(v,2**49)for v in Rm[i]]
        du=[[Ui[6*a+k][j]-Ui[6*b+k][j] for j in range(4)]for k in range(6)]
        dh=[[Hi[6*a+k][j]-Hi[6*b+k][j] for j in range(16)]for k in range(6)]
        for j in range(21):
            v=[X[6*a+k][j]-X[6*b+k][j] for k in range(6)]
            e=abs(sum(w[k]*v[k] for k in range(6))-jacref[i][j])+sum(rad[k]*abs(v[k])for k in range(6))
            jmax=max(jmax,e);jsq+=e**2
        for j in range(4):
            e=abs(sum(Wm[i][k]*du[k][j] for k in range(6)))+2**13*sum(Rm[i][k]*abs(du[k][j]) for k in range(6))
            tsq+=F(e,2**62*D)**2
        for j in range(16):
            x,y=divmod(j,4)
            e=abs(sum(Sm[i][k]*du[k][x]*du[k][y]+Wm[i][k]*D*dh[k][j] for k in range(6)))
            e+=2**13*sum(Rm[i][k]*(abs(du[k][x]*du[k][y])+D*abs(dh[k][j]))for k in range(6))
            hsq+=F(e,2**62*D**2)**2
        for j,(x,y,z) in enumerate(product(range(4),repeat=3)):
            m=[D*(dh[k][4*x+y]*du[k][z]+dh[k][4*y+z]*du[k][x]+dh[k][4*x+z]*du[k][y])for k in range(6)]
            t=[-du[k][x]*du[k][y]*du[k][z]for k in range(6)]
            raw=sum(Sm[i][k]*m[k]+Wm[i][k]*t[k] for k in range(6))
            width=2**13*sum(Rm[i][k]*(abs(m[k])+abs(t[k]))for k in range(6))
            need(C[i][j]==round(F(Q*raw,denom)),"raw cubic rounding")
            errors.append(F(abs(Q*raw-C[i][j]*denom)+Q*width,Q*denom))
    store=[binary64(x)for x in row["U"]]
    gap=sum((U[i][j]-store[4*i+j])**2 for i,j in product(range(36),range(4)))
    residual=packet["residuals"]
    for k,v in {"jacobian_entry_upper":jmax,"jacobian_frob_square":jsq,
                "tangent_residual_square":tsq,"hessian_residual_square":hsq,
                "stored_tangent_gap_square":gap}.items():
        need(F(residual[k])==v,k)
    lower=packet["lower"];mu,delta,W=map(F,[lower["mu"],lower["delta"],lower["W"]])
    need(0<mu and delta>=jmax and W>0 and W*(mu-26*delta)>=1,"robust inverse inequality")
    check_ldl(lower,jacref,mu,True,"reference")
    tangent=packet["tangent"];hessian=packet["hessian"]
    u0=F(tangent["op"]);b0=F(hessian["op"]);tres=F(tangent["residual_bound"]);hres=F(hessian["residual_bound"])
    need(u0>0 and b0>0,"proposal operator positivity")
    check_ldl(tangent,U,u0,False,"tangent");check_ldl(hessian,Hn,b0,False,"Hessian")
    need(tres>=0 and tres**2>=tsq and hres>=0 and hres**2>=hsq,"residual upper bounds")
    da=F(tangent["proposal_gap"]);db=F(hessian["proposal_gap"])
    need(da==FRAME*W*tres,"true tangent variation arithmetic")
    need(db==FRAME*W*(hres+F(7,2)*da*(2*u0+da)),"true Hessian variation arithmetic")
    direct=packet["direct"];r,bu,gp,gu,u,x,beta,t3,t4,l5=map(F,[direct[k]for k in ("r","budget","gapP","gapU","u","x","beta","t3","t4","l5")])
    need(r==binary64(row["r"]) and bu==binary64(row["n"]) and r>0 and bu>0,"original scalar inputs")
    need(gp>=0 and gu>=da and (gu-da)**2>=gap and u>=u0+da and x==FRAME and beta>=FRAME*b0+db,"source scalar transport")
    em=max(errors);esq=sum(e*e for e in errors);entry=F(cubic["entry_bound"]);frob=F(cubic["frob_bound"])
    need(F(cubic["max_entry_error"])==em and entry>=em,"cubic interval entry bound")
    need(F(cubic["exact_frob_square"])==esq and frob>=0 and frob**2>=30*64*entry**2,"cubic Frobenius bound")
    s0=F(cubic["spectral_center"]);c0=F(cubic["spectral_bound"]);gdef=F(cubic["gram_defect_bound"])
    actual=max(abs(F(sum(a*b for a,b in zip(C[i],C[j]))+sum(a*b for a,b in zip(fac[i],fac[j])),Q**2)-
                   (s0*s0 if i==j else 0))for i,j in product(range(30),repeat=2))
    need(F(cubic["max_gram_defect"])==actual and gdef>=actual and s0>0 and c0>0 and s0*s0+30*gdef<=c0*c0,"rounded cubic Gram defect")
    variation=W*(F(21,2)*(da*beta+u0*db)+5*da*(u*u+u0*u+u0*u0))
    need(F(cubic["direction_perturbation"])==variation and t3>=W*(c0+frob)+variation,"true cubic allowance")
    cs=list(map(F,packet["mixed_bounds"]))
    need(len(cs)==4 and all(c>=0 and c*c>=W*W*12*2**i for i,c in enumerate(cs)),"mixed derivative bounds")
    d0,d1,d2,d3=cs;speed=u+r*beta
    need(t4>=d2*u**4+3*d0*beta**2+6*d1*u*u*beta,"fourth allowance")
    need(l5>=10*d2*speed**3*beta+d3*speed**5+15*d1*beta**2*speed,"fifth allowance")
    cap=(bu-beta*r*r/2-gp-r*gu)/x;res=t3*r**3/6+t4*r**4/24+l5*r**5/120
    need(F(direct["tau_cap"])==cap and F(direct["residual"])==res,"direct cap/residual")
    if "tau" not in direct:
        need(direct["passes"] is False,"missing tau cannot pass")
        return False
    tau=F(direct["tau"]);rate=W*F(7,2)*x*(u*r+beta*r*r/2+x*tau)
    selfmargin=tau-res-rate*tau;phase=bu-(beta*r*r/2+x*tau+gp+r*gu)
    need(0<tau<cap and F(direct["rate"])==rate and F(direct["self_margin"])==selfmargin and F(direct["phase_margin"])==phase,"direct scalar arithmetic")
    passes=0<=rate<1 and selfmargin>0 and phase>0
    need(direct["passes"] is passes,"passes flag")
    return passes


def load_verify(packet_path,bundle_path,basis_path,atlas_path):
    raw=packet_path.read_bytes()
    pkt=json.loads(gzip.decompress(raw) if packet_path.suffix==".gz" else raw)
    source=pkt["source"]
    need(sha(atlas_path)==ATLAS_SHA==source["atlas_sha256"],"atlas SHA")
    need(sha(basis_path)==BASIS_SHA==source["basis_sha256"],"basis SHA")
    need(sha(bundle_path)==source["bundle_sha256"],"bundle SHA")
    return verify(pkt,json.loads(gzip.decompress(bundle_path.read_bytes())),
                  json.loads(basis_path.read_bytes()),json.loads(gzip.decompress(atlas_path.read_bytes())))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("packet","bundle","basis","atlas"):p.add_argument(arg,type=Path)
    a=p.parse_args()
    try: passed=load_verify(a.packet,a.bundle,a.basis,a.atlas)
    except (ValueError,KeyError,TypeError,IndexError) as e:p.exit(1,f"FAIL: {e}\n")
    print("PASS: exact source/numeric packet arithmetic; direct scalar passes =",passed,"(not Lean)")
