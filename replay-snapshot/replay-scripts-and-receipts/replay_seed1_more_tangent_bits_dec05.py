"""Retest seed 1 with the exact frame and a finer fixed-point tangent scale."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import types

import numpy as np

from assemble_actual_sc175_upper_join import put
from stage_seed1_from_published_stagec_dec05 import stage,checked_inputs,out,value
from check_seed0_hinted_cover import Labels,pack

bits=96
g, baseline, rounded=stage()
row,norms,trace=checked_inputs()
r,n,col,full=map(value,[row['r'],row['n'],*norms])
p=list(map(value,row['P']))
u=list(map(value,row['U']))
p_matrix=[p[i:i+6] for i in range(0,36,6)]
den=max(x.denominator for x in u)
assert den==g.DT==2**65
frame=[[[int(den*u[4*(6*j+i)+k]) for i in range(6)] for j in range(6)] for k in range(4)]
budgets={'rH':r,'n':n,'rcol':col*r+n,'rF':full*r+n}
g.KT2.G2BITS=bits
data=g.checker_data({'Prad':p_matrix,'That':frame,'rads':budgets})
assert all(data[k]==baseline[k] for k in ('R5','W0','EP','EU','epsU','epsP'))
assert data['par'].__dict__==baseline['par'].__dict__
assert data['tc'].__dict__==baseline['tc'].__dict__
assert data['tp'].__dict__==baseline['tp'].__dict__

checker=Path(g.KL2.__file__)
text=checker.read_text()
assert text.count('<< 64')==2
mirror=types.ModuleType('seed1_scaled_tangent_mirror')
mirror.__file__=str(checker)
exec(compile(text.replace('<< 64','<< '+str(bits)),str(checker),'exec'),mirror.__dict__)
print('same physical bars; kU at 64 and',bits,'bits:',baseline['t2'].lv[0]['kU'],data['t2'].lv[0]['kU'],flush=True)

folder=out/f'tangent-{bits}-bits'
folder.mkdir(exist_ok=True)
tangent='T2Data.lean'
g.write_t2data(folder,'NoFourMUBs.KernelAtlas.Seed1Check',
               'published seed 1 at its exact radian centre and dyadic frame',data)
f=folder/tangent
s=f.read_text()
assert s.count('DT = 2^60')==1
f.write_text(s.replace('DT = 2^60',f'DT = {den}'))

if __name__ == "__main__":
    labels=Labels(trace['labels'])
    leaves={}
    uncovered=[]
    counts=Counter()
    selected=(0,0)

    def check_terminal(_acc, nodes):
        ticks=np.array([x[0] for x in nodes],dtype=np.int64)
        addr=pack(ticks)
        try:
            tree=labels.cover(ticks)
        except ValueError:
            uncovered.append(addr)
            return True
        labels.check_tree(ticks,tree)
        leaves[addr]=tree
        counts['original_label' if type(tree) is int else 'refined_original_label']+=1
        return True

    keys=('par','tc','t2','W0','R5')
    args=[data[k] for k in keys]
    ok,stats,hints=mirror.run(*args,leaf_cb=check_terminal,only=selected)
    assert ok and stats['survivor',0]==len(leaves)+len(uncovered)
    counts['uncovered']=len(uncovered)
    report={'seed':1,'window':list(selected),'tangent_precision_bits':bits,'frame_denominator':den,
            'tangent_coefficients_sha256':sha256(f.read_bytes()).hexdigest(),
            'original_64_bit_kU':baseline['t2'].lv[0]['kU'],'new_kU':data['t2'].lv[0]['kU'],
            'preserves_phase_tree_and_all_physical_bars':True,
            'counts':dict(counts),'hint_count':len(hints[selected]),'uncovered_addresses':uncovered}
    put(folder/'window00-00.json',(json.dumps(report,indent=2)+'\n').encode())
    put(folder/'window00-00-witnesses.json',
        (json.dumps([hints[selected],sorted(leaves.items())],separators=(',',':'))+'\n').encode())
    print({k:v for k,v in report.items() if k!='uncovered_addresses'},flush=True)
