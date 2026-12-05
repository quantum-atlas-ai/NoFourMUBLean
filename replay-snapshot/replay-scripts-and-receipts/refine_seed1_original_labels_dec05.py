"""Refine the exact seed-1 phase bins against the original published candidate labels."""
from collections import Counter
import json
import numpy as np

from assemble_actual_sc175_upper_join import put
from stage_seed1_from_published_stagec_dec05 import stage,checked_inputs,out
from check_seed0_hinted_cover import Labels,pack

g,cd,_ = stage()
_,_,raw=checked_inputs()
labels = Labels(raw['labels'])
accepted={}
uncovered=[]
counts=Counter()
selected=(0,0)


def terminal(_acc,nodes):
    ticks = np.array([t[0] for t in nodes],dtype=np.int64)
    code = pack(ticks)
    assert code not in accepted
    try:
        tree = labels.cover(ticks)
    except ValueError:
        uncovered.append(code)
        counts['needs_new_tangent_or_label']+=1
        return True
    labels.check_tree(ticks,tree)
    accepted[code]=tree
    counts['original_label' if type(tree) is int else 'refined_original_label']+=1
    return True


ok, stats, hints = g.KL2.run(*[cd[k] for k in ('par','tc','t2','W0','R5')],leaf_cb=terminal,only=selected)
assert ok and stats['survivor',0]==len(accepted)+len(uncovered)
report={'window':list(selected),'words':len(hints[selected]),'counts':dict(counts),
        'accepted_with_source_labels':len(uncovered)==0,
        'missing_original_label_addresses':uncovered}
put(out/'window00-00-source-labels-refined.json',(json.dumps(report,indent=2)+'\n').encode())
put(out/'window00-00-source-label-witnesses.json',
    (json.dumps([hints[selected],sorted(accepted.items())],separators=(',',':'))+'\n').encode())
print({k:v for k,v in report.items() if k!='missing_original_label_addresses'},flush=True)
