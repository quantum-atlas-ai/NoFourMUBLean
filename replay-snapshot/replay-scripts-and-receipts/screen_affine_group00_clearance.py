"""Try the published affine arithmetic on the pilot charts before constructing a Laurent-mode proof."""
from pathlib import Path
from fractions import Fraction as Q
import itertools,json,sys
w,t=map(Path,sys.argv[1:3]);sys.path.insert(0,str(w/'pursuits/mub6/experiments'))
from check_seed0_affine_strictness import ATLAS,EXPECTED_SHA256,COARSE,load_cert,trig_point,phase_forms,polynomial
atlas=load_cert(ATLAS);out={}
for n in [2346,2569,2598,2634]:
 row=atlas['seeds'][n]
 theta=[Q.from_float(float.fromhex(v)) for v in row['theta0']];frame=[Q.from_float(float.fromhex(v)) for v in row['Mth']];radius=Q.from_float(float.fromhex(row['r']))
 co=[tuple(Q((v*COARSE).__floor__(),COARSE) for v in trig_point(x)) for x in theta];out[n]={'coarse':[[int(a*COARSE),int(b*COARSE)] for a,b in co], 'halves':{}}
 for div in [1,2,4]:
  # 2*j-3 is the source affine code's input tag. Use the div equally sized cells of [-1,1].
  tags=[Q(k)-Q(div-4,2) for k in range(div)];slopes=[tuple(radius*frame[i*4+j]/div for j in range(4)) for i in range(4)]
  minQ=None;nchecks=0
  for cell in itertools.product(tags,repeat=4):
   b=polynomial([phase_forms(co[i],slopes[i],cell) for i in range(4)]).lower();nchecks+=1
   if minQ is None or minQ>b:minQ=b
   if b<=Q(1,2):break
  out[n]['halves'][div]={'count':nchecks,'scaled_lower':int((minQ*2**32).__floor__()),'all':nchecks==div**4 and minQ>Q(1,2)}
  print(n,div,nchecks,float(minQ),out[n]['halves'][div]['all'],flush=True)
  if out[n]['halves'][div]['all']:break
(t/'pilot-affine-clearance-source.json').write_text(json.dumps({'atlas_sha256':EXPECTED_SHA256,'charts':out},indent=2)+'\n')
