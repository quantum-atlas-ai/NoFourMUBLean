"""Generate ordered, exact seed-1 phase witnesses at the finer tangent scale."""
from collections import Counter
from hashlib import sha256
import json
import sys

import numpy as np

from assemble_actual_sc175_upper_join import put
from replay_seed1_more_tangent_bits_dec05 import data,folder,mirror,rounded,g
from check_seed0_hinted_cover import Labels,pack
from stage_seed1_from_published_stagec_dec05 import checked_inputs


def computational_labels(labels):
    """Exact vectorized lookup of the same rational test as klabels.first_label."""
    xyz=np.array([w for w,_,_ in labels],dtype=np.int64)
    kappa=6*192**2
    bound=np.array([int(kappa*(s-g.KL.XBAR)**2) if s>=g.KL.XBAR else -1
                    for _,s,_ in labels],dtype=np.int64)

    def first(tick, current):
        assert current is labels
        d=(np.asarray(tick,dtype=np.int64)-xyz+96)%192-96
        score=6*(d*d).sum(1)-d.sum(1)**2
        found=np.flatnonzero(score<=bound)
        return int(found[0]) if len(found) else None

    return first


_,_,original=checked_inputs()

def window(a,b):
    labels=rounded
    source_labels=Labels(original['labels'])
    records=[]
    counts=Counter()
    no_label=[]
    refined=[]
    prior=g.KL.first_label
    g.KL.first_label=computational_labels(labels)
    roots=data['R5']
    try:
        for j,root in enumerate(roots[2]):
            local_roots=[roots[0],roots[1],[root],roots[3],roots[4]]
            params=[data[k] for k in ('par','tc','t2','W0')]
            ok, stats, table=mirror.run(*params,local_roots,only=(a,b),labels=labels)
            counts.update({f'{k[0]}_{k[1]}':v for k,v in stats.items()})
            if not ok:
                def finish(_,nodes):
                    tick=np.array([x[0] for x in nodes],dtype=np.int64)
                    if g.KL.first_label(tuple(tick),labels) is not None:
                        return True
                    try:
                        tree=source_labels.cover(tick)
                    except ValueError:
                        no_label.append(pack(tick))
                        return True
                    source_labels.check_tree(tick,tree)
                    refined.append([pack(tick),tree])
                    return True
                mirror.run(*params,local_roots,only=(a,b),leaf_cb=finish)
            records.append({'third_root_index':j,'third_root_tick':root[0],
                            'accepted_with_simple_labels':ok,'hints':table[a,b]})
    finally:
        g.KL.first_label=prior
    report={'seed':1,'window':[a,b],'tangent_bits':96,
            'tangent_data_sha256':sha256((folder/'T2Data.lean').read_bytes()).hexdigest(),
            'all_accepted_with_simple_labels':all(r['accepted_with_simple_labels'] for r in records),
            'counts':dict(counts),'third_roots':records,
            'refined_label_candidates':refined,'uncovered_candidates':no_label}
    destination=folder/'slabs'
    destination.mkdir(exist_ok=True)
    f=destination/f'Slab{a:02}_{b:02}.json'
    put(f,(json.dumps(report,indent=2)+'\n').encode())
    print((a,b), 'hints',sum(len(r['hints']) for r in records), 'refined',len(refined),
          'uncovered',len(no_label), flush=True)


def main():
    if sys.argv[1:]==['--all']:
        for a in range(12):
            for b in range(12):
                f=folder/'slabs'/f'Slab{a:02}_{b:02}.json'
                if f.exists():
                    continue
                window(a,b)
    else:
        a,b=map(int,sys.argv[1:])
        assert 0<=a<12 and 0<=b<12
        window(a,b)


if __name__=='__main__':
    main()
