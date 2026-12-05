"""Read the source frames and fit their affine normal errors directly in the SC175 frame."""
from fractions import Fraction as F
import gzip,json,hashlib,math,sys
from continue_proofs_dec03 import t,w
sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
from export_fourier_seed_enclosures import WITNESS_SHA
def sq(v):return sum(x*x for x in v)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def center(v):return [v[6*i+j]-sum(v[6*i:6*i+6])/6-sum(v[j::6])/6+sum(v)/36 for i in range(6) for j in range(6)]
def variation(v,vs,r):return math.sqrt(float(sq(v)))+float(r)*math.sqrt(sum(float(sq(z)) for z in vs))
sg=[1,-1]*3;al=[1,-2,1]*2;be=[1,1,-2]*2
fixed=[[F(a[i]*b[j],6) for i in range(6) for j in range(6)] for a,b in [(sg,al),(sg,be),(al,sg),(be,sg)]]
def split(v):
 ys=[dot(z,v) for z in fixed]
 coeff=[(2*ys[i]+ys[i^1])/3 for i in range(4)]
 err=[x-dot(coeff,z) for x,z in zip(v,zip(*fixed))]
 return coeff,err
def main():
 rows=gzip.decompress((w/'pursuits/mub6/notes/fourier-seed-enclosures.json.gz').read_bytes());assert hashlib.sha256(rows).hexdigest()==WITNESS_SHA
 seeds=read_atlas();reports=[]
 for row in json.loads(rows):
  s=seeds[row['index']];r,n=map(decode_dyadic,[s['r'],s['n']]);p,d=([decode_dyadic(x) for x in s[k]] for k in ('P','U'))
  perm=[6*row['rows'][i]+row['columns'][j] for i in range(6) for j in range(6)];back=[perm.index(i) for i in range(36)]
  lifts=[row['rows'][i]*row['columns'][j]%6+6*row['winding'][6*i+j] for i in range(6) for j in range(6)]
  pi=F(314159265358979323846,10**20)
  cp=center([p[ix] - pi*lifts[ix]/3 for ix in back])
  ds=[center([d[4*ix+k] for ix in back]) for k in range(4)]
  coeff0,resid0=split(cp)
  mat,rems=zip(*(split(v) for v in ds))
  row['center_normal']=math.sqrt(float(sq(resid0)))
  row['normal']=variation(resid0,rems,r)+float(n)
  row['tangent']=variation(coeff0,mat,r)
  row['l1normal']=row['center_normal']+float(r)*sum(math.sqrt(float(sq(z))) for z in rems)+float(n)
  row['maxcol_center']=max(math.sqrt(float(sq(cp[j::6]))) for j in range(6))
  row['center_plus_raw_tangent']=row['center_normal']+float(n+r)
  reports.append(row)
 print('4:',[(v['index'],*[round(v[k],9) for k in ('center_normal','normal','l1normal','tangent','maxcol_center','center_plus_raw_tangent')]) for v in reports[:4]])
 print('97 maxima:',{k:max(v[k] for v in reports) for k in ('center_normal','normal','l1normal','tangent','maxcol_center','center_plus_raw_tangent')})
 print('Under thresholds:',sum(v['normal']<.02501 for v in reports),sum(v['tangent']<.175002 for v in reports))
if __name__=='__main__':main()
