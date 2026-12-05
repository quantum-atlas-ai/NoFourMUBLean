"""Try the upstream least-squares directions in the exact seed-1 tangent checker."""
import json
from itertools import product
from pathlib import Path

import numpy as np

from assemble_actual_sc175_upper_join import put
from stage_seed1_from_published_stagec_dec05 import stage,checked_inputs,out,value
from check_seed0_hinted_cover import unpack,pack

g, cd, _ = stage()
record,_,trace=checked_inputs()
missing=set(json.loads((out/'window00-00-source-labels-refined.json').read_bytes())[
    'missing_original_label_addresses'])
original=set(missing)

def trees_index(roots):
    boxes=[{} for _ in range(4)]
    def add(tree,d):
        boxes[d][tree[0]]=tree
        if d:
            for x in tree[2:4]:
                add(x,d-1)
    for tree in roots:
        add(tree,3)
    return boxes

indices=[trees_index(trees) for trees in cd['R5']]
P=np.array([float(value(s)) for s in record['P']]).reshape(6,6)/g.SC.TWO_PI
T=np.array([float(value(s)) for s in record['U']]).reshape(6,6,4)
eP=g.SC.cis_centre(P)
rH=float.fromhex(trace['args_hex']['rH'])

def proposes(phase_locations,d):
    ticks=np.array([(0,*u) for u in phase_locations],dtype=np.int64)
    phase=g.SC.cis_table(ticks)
    q=phase[:,:,None]*eP[None,:,:]/g.SC.SQ6
    S=q.sum(axis=1)
    J=-(S.conj()[:,None,:]*q).imag
    c=(np.abs(S)**2-1)/(2*g.SC.TWO_PI)
    B=np.einsum('nji,jik->nik',J,T)
    a=2**d/192
    A=np.concatenate((a*J[:,1:,:],rH*B.transpose(0,2,1)),axis=1)
    A2=A.transpose(0,2,1)@A
    opt=[]
    keepers=[]
    for lam in (1e-12,1e-9,1e-6,1e-3):
        x=np.linalg.solve(A2+lam*np.eye(6)[None],c[:,:,None])[:,:,0]
        for offset in (0,np.mean(x,axis=1),np.median(x,axis=1),(x.min(axis=1)+x.max(axis=1))/2):
            p=x-np.broadcast_to(offset,(len(x),))[:,None]
            scale=np.maximum(np.abs(p).max(axis=1),1e-300)
            opt.append(np.round(p/scale[:,None]*511).astype(np.int64))
            if lam==1e-12 and isinstance(offset,int):
                keepers=x
    for wJ,wB in [(2,1),(1,2),(4,1),(1,4)]:
        A=np.concatenate((wJ*a*J[:,1:,:],wB*rH*B.transpose(0,2,1)),axis=1)
        x=np.linalg.solve(A.transpose(0,2,1)@A+1e-12*np.eye(6)[None],c[:,:,None])[:,:,0]
        for offset in (np.mean(x,axis=1),np.median(x,axis=1)):
            p=x-offset[:,None]
            scale=np.maximum(np.abs(p).max(axis=1),1e-300)
            opt.append(np.round(p/scale[:,None]*511).astype(np.int64))
    return zip(*(mat.tolist() for mat in opt),strict=True)

def outer_midpoint(x,d):
    return (x//(2**(d+1))*2+1)*2**d

found = {}
for d in range(3,-1,-1):
    by_parent={}
    for address in sorted(missing):
        key=tuple(outer_midpoint(k,d) for k in unpack(address))
        by_parent.setdefault(key,[]).append(address)
    if not by_parent:
        break
    for ticks,options in zip(by_parent,proposes(by_parent,d),strict=True):
        nodes=[indices[i][d][k] for i,k in enumerate(ticks)]
        exact=g.KT2.bin_data(cd['par'],cd['tc'],[cd['W0'],*[node[1] for node in nodes]])
        encodings={g.KL2.encode_linear(y) for y in options if len(y)==6 and any(y)}
        for hint in sorted(encodings):
            if g.KL2.tang2(cd['par'],cd['t2'],d,hint,exact):
                addresses=by_parent[ticks]
                missing.difference_update(addresses)
                found[d,pack(ticks)]={'hint':hint,'rejected_descendants':addresses}
                break
    print('phase depth',d,'uncovered descendants',len(missing),'new exact witnesses',len(found),flush=True)
rejected = [n for v in found.values() for n in v['rejected_descendants']]
assert len(rejected)==len(set(rejected)) and set(rejected)==original.difference(missing)
report={'owner_seed':1,'first_pair_window':[0,0],'prior_uncovered':len(original),
        'resolved':len(rejected),'remaining':len(missing),
        'witnesses':{'%d,%d'%a:z for a,z in found.items()},'remaining_addresses':sorted(missing)}
put(out/'window00-00-retested-source-tangent-directions.json',(json.dumps(report,indent=2)+'\n').encode())
