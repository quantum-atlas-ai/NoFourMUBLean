"""Exact interval capture of original parameter/normal derivative tensors.

The original whole-ball model is evaluated unmodified at the pinned source.
Capture raw c,d,a2 matrices, their actual W projections and the 90 monomial
L3a terms. This is source arithmetic, not a proof of their real Lean binding.
"""
import argparse, gzip, hashlib, itertools, json
from pathlib import Path
from fractions import Fraction
from capture_atlas_center_sides import capture, endpoints, matrix, rational, COMMIT, CODE
from atlas_affine_transfers import read_atlas, ARCHIVE_SHA

def encode_mat(a):return matrix(a,endpoints)
def encode_complex(a):return [endpoints(a.real),endpoints(a.imag)]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def capture_tensors(checkout, atlas, seed):
    raw=read_atlas(atlas);seen={}
    def inspect(loc):
        import wholeball as Z
        from flint import ctx, arb, acb, arb_mat
        old=ctx.prec;ctx.prec=224
        try:
            W,H,X,U,H2=(loc[k]for k in ('W','H','X','Ue','H2'))
            z,s,t,dx=(loc[k]for k in ('z','s','t','dx'))
            assert (W.nrows(),W.ncols())==(21,30)
            assert (s.nrows(),s.ncols())==(90,4) and (t.nrows(),t.ncols())==(90,16) and (dx.nrows(),dx.ncols())==(90,21)
            c=Z.derivative2(z,s,dx);d=Z.derivative2(z,dx,dx)
            assert (c.nrows(),c.ncols())==(30,84) and (d.nrows(),d.ncols())==(30,441)
            cp=W*c;dp=W*d
            assert all(a.overlaps(b)for a,b in zip(cp.entries(),loc['Cm'].entries()))
            assert all(a.overlaps(b)for a,b in zip(dp.entries(),loc['Dm'].entries()))
            a2=arb_mat(30,336)
            for p in range(15):
                for i,j,k in itertools.product(range(4),range(4),range(21)):
                    col=(4*i+j)*21+k
                    a=sum((z[6*p+l]*acb(-t[6*p+l,4*i+j]*dx[6*p+l,k],
                          -s[6*p+l,i]*s[6*p+l,j]*dx[6*p+l,k])for l in range(6)),acb(0))
                    a2[p,col]=a.real;a2[p+15,col]=a.imag
            a2p=W*a2
            a2norm=Z.spectral(a2p)
            # Two interval associations may have different widths; both must
            # enclose the same exact norm estimate or be retained separately.
            terms=[];total=arb(0)
            for a in range(90):
                kr=[];ki=[]
                for i in range(21):
                    w=acb(W[i,a//6],-W[i,15+a//6])*z[a]
                    kr.append(w.real);ki.append(w.imag)
                ca=sum((w*w for w in kr),arb(0))
                cb=sum((u*v for u,v in zip(kr,ki)),arb(0))
                cc=sum((w*w for w in ki),arb(0))
                cn=((ca+cc+((ca-cc)**2+4*cb*cb).sqrt())/2).sqrt()
                sn=sum((s[a,j]**2 for j in range(4)),arb(0)).sqrt()
                tn=Z.spectral(arb_mat([[t[a,4*i+j]for j in range(4)]for i in range(4)]))
                dxn=sum((dx[a,k]**2 for k in range(21)),arb(0)).sqrt()
                an=sn+loc['ra']*tn
                term=cn*dxn*(an**3+3*tn*an);total+=term
                terms.append({'row':a,'amplitude':endpoints(cn),'velocity':endpoints(sn),
                              'curvature':endpoints(tn),'normal':endpoints(dxn),'speed':endpoints(an),
                              'term':endpoints(term)})
            assert total.overlaps(loc['L3a']),"different original L3a term grouping"
            seen.update({'source_matrices':{'W':encode_mat(W),'U':encode_mat(U),'H2':encode_mat(H2),'X':encode_mat(X),
                            'H':matrix(H,encode_complex),'center_products':[encode_complex(v)for v in z]},
                         'raw':{'c':encode_mat(c),'d':encode_mat(d),'a2':encode_mat(a2)},
                         'projected':{'c':encode_mat(cp),'d':encode_mat(dp),'a2':encode_mat(a2p)},
                         'spectral':{'recomputed_c':endpoints(Z.spectral(cp)),'recomputed_d':endpoints(Z.spectral(dp)),
                                     'recomputed_a2':endpoints(a2norm),'original_c':endpoints(loc['c']),
                                     'original_d':endpoints(loc['d']),'original_a2':endpoints(loc['a2']),
                                     'original_L3a':endpoints(loc['L3a']),'recomputed_L3a':endpoints(total)},
                         'L3a_terms':terms,'scalar':{k:endpoints(loc[k])for k in ('ra','u','x','beta','tau','q','b0','t3','t4','L5','L3')}})
        finally:ctx.prec=old
    source=capture(checkout,seed,atlas=raw,wholeball_return=inspect)
    assert seen and len(seen['L3a_terms'])==90
    return {'scope':'actual original interval tensors and exact source arithmetic only; no Lean source binding',
            'seed':seed,'upstream':COMMIT,'atlas_sha256':ARCHIVE_SHA,'original_source_sha256':sha(checkout/CODE/'wholeball.py'),
            'original_center':source,**seen}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('checkout',type=Path);p.add_argument('atlas',type=Path);p.add_argument('out',type=Path);p.add_argument('--seed',type=int,required=True);a=p.parse_args()
    r=capture_tensors(a.checkout.resolve(),a.atlas.resolve(),a.seed)
    a.out.write_bytes(gzip.compress((json.dumps(r,separators=(',',':'))+'\n').encode(),mtime=0))
    print('seed',a.seed,'captured raw c/d/a2',len(r['raw']['c']),len(r['raw']['d']),len(r['raw']['a2']),
          '90 L3a terms',sha(a.out),flush=True)
if __name__=='__main__':main()
