import itertools,math,json
import numpy as np
from check_seed0_full_radius_strictness import source_polynomial
from check_atlas_tangent_norms import read_atlas
p=source_polynomial()
pairs=[(h,c*(1 if not any(h) else 2)) for h,c in p.items() if h>=tuple(-v for v in h)]
freq=np.array([row[0] for row in pairs]); coeff=np.array([row[1] for row in pairs])
s=read_atlas()
# Unique entries of the order-k derivative in the four direction coordinates.
order=5
sym=[]
for k in range(order+1):
    idx=np.array(list(itertools.combinations_with_replacement(range(4),k)),dtype=int).reshape(-1,k) if k else ()
    mult=np.array([math.factorial(k)/math.prod(math.factorial(np.count_nonzero(x==i)) for i in range(4)) for x in idx]) if k else [1]
    sym.append((idx,mult))
res=[]
for ix,row in enumerate(s):
    theta=np.array([float.fromhex(x) for x in row['theta0']]); m=np.array([float.fromhex(x) for x in row['Mth']]).reshape(4,4)*float.fromhex(row['r'])
    a=freq@m; val=coeff*np.exp(1j*(freq@theta)); norm=np.linalg.norm(a,axis=1)
    total=val.real.sum(); rk=[total]; ratio=[]
    for k in range(1,order+1):
        idx,mult=sym[k]
        v=(1j**k*val).real
        values=np.ones((len(a),len(idx)))
        for j in range(k): values*=a[:,idx[:,j]]
        tensor=v@values
        bound=np.sqrt(np.dot(mult,tensor*tensor))/math.factorial(k)
        total-=bound;rk.append(bound)
        tail=np.dot(abs(coeff),norm**(k+1))/math.factorial(k+1)
        ratio.append(total-tail)
    res.append([ix,rk,ratio])
print('positive counts', [sum(r[2][k]>0 for r in res) for k in range(order)], 'worst lower', min(r[2][-1] for r in res))
open('/home/agony/.qatlas-lean-lib/tmp/mub6-certified-cubic-logs-20261202/screen-chart-strictness.json','w').write(json.dumps(res))
