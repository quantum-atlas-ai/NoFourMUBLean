"""Locate the first released Stage C filter applied to each outstanding exact bin."""
from collections import Counter,defaultdict
import json

import numpy as np

from assemble_actual_sc175_upper_join import put
from stage_seed1_from_published_stagec_dec05 import stage,checked_inputs,out,value
from check_seed0_hinted_cover import unpack,pack

g,_,_=stage()
record,_,trace=checked_inputs()
SC=g.SC
P=np.array([float(value(s)) for s in record['P']]).reshape(6,6)/SC.TWO_PI
T=np.array([float(value(s)) for s in record['U']]).reshape(36,4)
r,rF,rH,nN=(float.fromhex(trace['args_hex'][key]) for key in ('rcol','rF','rH','nN'))
rF=min(rF,SC.SQ6*r)
K,eP=SC.opnorm_bound(P),SC.cis_centre(P)
todo=set(json.loads((out/'window00-00-retested-source-tangent-directions.json').read_bytes())['remaining_addresses'])
original=set(todo)
classes={}
summary=Counter()
for d in range(3,-1,-1):
    parents=defaultdict(list)
    for point in sorted(todo):
        ticks=tuple((k//(2**(d+1))*2+1)*2**d for k in unpack(point))
        parents[ticks].append(point)
    us=np.array(list(parents),dtype=float)/192
    single=SC.single_tests(us,P,r,96//2**d,K,eP,rF)
    keep=np.flatnonzero(single)
    tangent=np.ones(len(us),dtype=bool)
    if len(keep):
        tangent[keep]=SC.tangent_tests(us[keep],P,r,96//2**d,K,eP,rF,T,rH,nN)
    for x,y,(ticks,children) in zip(single,tangent,parents.items(),strict=True):
        if x and y:
            continue
        index=f'{d},{pack(ticks)}'
        tests='tangent' if x else 'single'
        classes[index]={'released_test':tests,'removed_candidates':children}
        summary[tests,len(children)]+=1
        todo.difference_update(children)
    print('depth',d,'remaining after classified source tests',len(todo),flush=True)
assert not todo
report={'seed':1,'window':[0,0],'exact_candidates_traced':len(original),
        'released_single_test_descendants':sum(len(x['removed_candidates']) for x in classes.values() if x['released_test']=='single'),
        'released_tangent_test_descendants':sum(len(x['removed_candidates']) for x in classes.values() if x['released_test']=='tangent'),
        'first_original_filter':classes}
put(out/'diagnostic-released-pruning-candidates.json',(json.dumps(report,indent=2)+'\n').encode())
print({k:v for k,v in report.items() if k!='first_original_filter'},flush=True)
