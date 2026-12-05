from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys,json,hashlib
from check_seed0_affine_strictness import COARSE, phase_forms, polynomial, trig_point
from check_atlas_tangent_norms import read_atlas
from check_seed_atlas_cap_rows import decode_dyadic
atlas=read_atlas()
for i in [2346,2569,2598,2634]:
 row=atlas[i];theta=list(map(decode_dyadic,row['theta0']));frame=list(map(decode_dyadic,row['Mth']));radius=decode_dyadic(row['r']);base=[tuple(Q((x*COARSE).__floor__(),COARSE) for x in trig_point(v)) for v in theta]; print('seed',i,'r',float(radius),flush=True)
 for n in [1,2,4]:
    slopes=[tuple(radius*frame[4*j+k]/n for k in range(4)) for j in range(4)]
    lowmin=None;worst=None;checked=0
    for idx in product(range(n),repeat=4):
        cell=tuple(Q(2*j-n+4,2) for j in idx)
        lower=polynomial([phase_forms(base[j],slopes[j],cell) for j in range(4)]).lower()
        if lowmin is None or lower<lowmin:lowmin=lower;worst=idx
        checked+=1
        if lower<=Q(1,2):break
    print('subdivisions',n,'cells tried',checked,'minimum',float(lowmin),'worst',worst,flush=True)
    if lowmin>Q(1,2) and checked==n**4:break
