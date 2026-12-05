import json,gzip,collections,time
from pathlib import Path
p=Path('/home/agony/.qatlas-lean-lib/tmp/mub6-single-pursuit-20261203/pursuits/mub6/notes/seed0-stagec-geometry.json.gz')
with gzip.open(p) as f:data=json.load(f)
from fractions import Fraction as F
labels=data['labels'];rad=[F(n,d) for _,n,d,_ in labels]
coords=[(0,*(u//192**j%192 for j in range(5))) for u,*_ in labels]
shapes=set();types=set();ordered=set()
def canon(k):
 s=sorted(k);g=tuple((s[(i+1)%6]-s[i])%192 for i in range(6));rev=g[::-1];return min(t[i:]+t[:i] for t in (g,rev) for i in range(6))
for a in range(len(labels)):
 for b in range(a):
  k=tuple((x-y)%192 for x,y in zip(coords[b],coords[a]));key=canon(k);ordered.add(k);shapes.add(key);types.add((key,rad[a]+rad[b]))
print('pairs',741*740//2,'ordered',len(ordered),'cyclic shapes',len(shapes),'with radii',len(types),'distinct radii',len(set(rad)))
