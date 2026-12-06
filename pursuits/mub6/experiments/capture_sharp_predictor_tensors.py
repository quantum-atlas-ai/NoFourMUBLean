"""Recompute the original uncompressed third/fourth source jets with exact dyadics.

No floating arithmetic or upstream execution is required: the verified capture
contains source H/U/H2/W boxes. Output interval matrices are exact polynomial
enclosures, not a proof that these boxes enclose the corresponding Lean objects.
"""
import argparse
import gzip
import hashlib
import itertools
import json
from fractions import Fraction as F
from pathlib import Path

from check_sharp_normal_tensors import integer_matrix, add, neg, mul, cproduct
from emit_sharp_normal_gram import certificate, source

ZERO=(0,0)

def isum(xs):
    lo=hi=0
    for a,b in xs:
        lo+=a;hi+=b
    return lo,hi

def iprod(xs):
    ans=(1,1)
    for a in xs:
        ans=mul(ans,a)
    return ans

def encode(A,e):
    return [[[[a,e],[b,e]] for a,b in row] for row in A]

def scaled(a, exponent, common):
    return tuple(x<<(exponent-common) for x in a)

def derive(packet):
    M=packet["source_matrices"]
    z,ze=integer_matrix(M["center_products"])
    w,we=integer_matrix(M["W"])
    def difference(key):
        m,e=integer_matrix(M[key])
        return [[add(a,neg(b))for a,b in zip(m[6*i+k],m[6*j+k])]
                for i,j in itertools.combinations(range(6),2)for k in range(6)],e
    s,se=difference("U");t,te=difference("H2")
    result={}
    for n in (3,4):
        cols=list(itertools.product(range(4),repeat=n))
        if n==3:
            ex=min(te+se,3*se)
        else: ex=min(4*se,2*te,te+2*se)
        raw=[[ZERO for _ in cols]for _ in range(30)]
        for p in range(15):
            for ci,idx in enumerate(cols):
                acc=[ZERO,ZERO]
                for k in range(6):
                    r=6*p+k
                    ss=s[r];tt=lambda i,j:t[r][4*i+j]
                    if n==3:
                        i,j,l=idx
                        re=scaled(neg(isum((mul(tt(i,j),ss[l]),mul(tt(i,l),ss[j]),mul(tt(j,l),ss[i])))),te+se,ex)
                        im=scaled(neg(iprod(ss[i]for i in idx)),3*se,ex)
                    else:
                        i,j,l,o=idx
                        cross=isum((mul(tt(i,j),tt(l,o)),mul(tt(i,l),tt(j,o)),mul(tt(i,o),tt(j,l))))
                        re=add(scaled(iprod(ss[i]for i in idx),4*se,ex),scaled(neg(cross),2*te,ex))
                        im=scaled(neg(isum(iprod([tt(idx[a],idx[b]),*(ss[idx[c]]for c in range(4)if c!=a and c!=b)])
                                             for a,b in itertools.combinations(range(4),2))),te+2*se,ex)
                    v=cproduct(z[r],(re,im))
                    acc=[add(a,b)for a,b in zip(acc,v)]
                raw[p][ci],raw[p+15][ci]=acc
        projected=[[isum(mul(a,b)for a,b in zip(row,col))for col in zip(*raw)]for row in w]
        result[f"t{n}"]={"raw":encode(raw,ex+ze),"projected":encode(projected,ex+ze+we)}
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("packet",type=Path);p.add_argument("out",type=Path);p.add_argument("lean_out",type=Path)
    args=p.parse_args()
    digest=hashlib.sha256(args.packet.read_bytes()).hexdigest()
    packet=json.loads(gzip.decompress(args.packet.read_bytes()))
    assert packet["seed"]==3
    out={"seed":3,"parent_sha256":digest,"scope":"exact third/fourth interval polynomial numerical matrices, not physical Lean binding",
         "matrices":derive(packet)}
    args.out.write_bytes(gzip.compress(json.dumps(out,separators=(",",":")).encode(),mtime=0))
    psha=hashlib.sha256(args.out.read_bytes()).hexdigest()
    args.lean_out.mkdir(parents=True,exist_ok=True)
    meta={}
    # Use the same sharp budget constants as the exact original scalar proof.
    for k,budget in (("t3",F("3.194608")),("t4",F("4.468210"))):
        rows,factors,s,c,mass,defect=certificate(out["matrices"][k]["projected"],budget,shift_gap=F(1,10**7))
        path=args.lean_out/(k.upper()+".lean")
        path.write_text(source(k.upper(),rows,factors,s,c,psha))
        meta[k]={"entries":len(rows)*len(rows[0]),"raw_entries":30*len(rows[0]),"bound":str(c),
                 "total_budget":str(budget),"round_interval_error_squared":str(mass),
                 "gram_max_defect":str(defect),"source_sha256":hashlib.sha256(path.read_bytes()).hexdigest()}
        print(k,meta[k]["entries"],float(c),float(mass),float(defect),flush=True)
    (args.lean_out/"predictor-packet.json").write_text(json.dumps({"source_packet_sha256":psha,"parent_sha256":digest,"matrices":meta},indent=2)+"\n")

if __name__=="__main__":
    main()
