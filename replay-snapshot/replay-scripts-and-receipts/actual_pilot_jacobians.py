"""Retain source 30-by-21 physical Jacobian boxes and certify their Gram invertibility by a rational row test."""
from pathlib import Path
from fractions import Fraction as F
import gzip,hashlib,json,sys
t=Path(__file__).resolve().parent;w=t.parent/'mub6-single-pursuit-20261203';up=t.parent/'mub6-intake-20261201/no-four'
sys.path.insert(0,str(w/'pursuits/mub6/experiments'));from capture_atlas_center_sides import capture,endpoints,rational,matrix
from cover_seed_atlas_spheres import load_cert
from check_seed_atlas_cap_rows import ATLAS,EXPECTED_SHA256
from flint import ctx
atlas=load_cert(ATLAS);out=t/'pilot-jacobian-boxes';out.mkdir(exist_ok=True);s=2**24;eps=F(1,2**20)
def emit(n):
 data={}
 def observe(src):
  old=ctx.prec
  try:
   ctx.prec=224
   actual=matrix(src['J']*src['X'],endpoints);left=matrix(src['W'],endpoints);mid=lambda x:round((rational(x[0])+rational(x[1]))*s/2)
   a=[[mid(z) for z in r] for r in actual];b=[[mid(z) for z in r] for r in left]
   errors=[max(abs(rational(z[k])-F(q,s)) for k in (0,1)) for row,rr in zip(actual,a,strict=True) for z,q in zip(row,rr,strict=True)]
   assert len(a)==30 and len(b)==21 and len(errors)==30*21 and max(errors)<eps
   rowTests=[]
   for i,bi in enumerate(b):
    miss=sum(abs((s*s if i==j else 0)-sum(bik*ak[j] for bik,ak in zip(bi,a,strict=True))) for j in range(21))
    lhs=F(miss,s*s)+21*F(sum(map(abs,bi)),s)*eps
    assert lhs<1,(n,i,float(lhs));rowTests.append(lhs)
   data.update({'seed':n,'jacobian_arb_endpoints':actual,'scale':s,'jacobian_ref':a,'left_ref':b,'entry_bound':str(eps),'maximum_component_error':str(max(errors)),'row_defect_upper':list(map(str,rowTests))})
  finally:ctx.prec=old
 report=capture(up,n,atlas=atlas,wholeball_return=observe);assert data and report['seed_index']==n
 data.update({'source_atlas_sha256':EXPECTED_SHA256,'upstream':report['upstream_commit'],'versions':report['versions']})
 file=out/(str(n)+'.json.gz')
 with file.open('wb') as fd,gzip.GzipFile(filename='',mode='wb',fileobj=fd,mtime=0) as gz:gz.write((json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode())
 print(n,'21 verified rows, max norm defect bound',float(max(map(F,data['row_defect_upper']))),'box entry error',float(max(map(F,[data['maximum_component_error']]))),flush=True)
for n in (2346,2569,2598,2634):emit(n)
