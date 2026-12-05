"""Authenticate the two new genuine Group00 declarations and their actual dependencies."""

from pathlib import Path
import hashlib
import json
import re
import sys

from continue_proofs_dec03 import done,t

n=Path(sys.argv[1])
qa=t/'group00-geometry-qa'
release=t/'four-center-rectangles'
pursuit=n/'pursuits/mub6'
kit=pursuit/'formalization/joint'
note=pursuit/'notes/fourier-group00-center-enclosures.json'
d=json.loads(note.read_bytes())
mathlib='56a005855ea17e0b0958f73ec801ae140b0a1679'
assert json.loads((qa/'lake-manifest.json').read_bytes())['packages'][0]
pins={p['name']:p['rev'] for p in json.loads((qa/'lake-manifest.json').read_bytes())['packages']}
assert pins['mathlib']==mathlib
stages=[
 ('actual_gram_2569','Actual2569','Actual.seed2569','genuine-center-physical-gram-2569',
  'The genuine local physical completion at seed 2569 has the bounded phase lift, positive definite frozen normal Gram, nonsingular determinant and left inverse.'),
 ('conditional_continuation_2634','Envelope2634','Envelope.seed2634','original-germ-quantitative-enclosure-2634',
  'The original signed physical germ and genuine center lift at seed 2634 discharge the local premises of the full-radius continuation; the four uniform analytic estimates remain hypotheses.'),
]
for seed in (2598,2634):
    gate=f'genuine-center-physical-gram-{seed}'
    if done(gate):
        stages.append((f'actual_gram_{seed}',f'Actual{seed}',f'Actual.seed{seed}',gate,
            f'The genuine local physical completion at seed {seed} has the bounded phase lift, positive definite frozen normal Gram, nonsingular determinant and left inverse.'))
base=Path('MUB6Joint/PilotBox')
digest=lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
for key,leaf,claim,gate,scope in stages:
    assert done(gate)
    mod=f'MUB6Joint.PilotBox.{leaf}'
    theorem=f'MUB6Joint.PilotBox.{claim}'
    rel=base/(leaf+'.lean')
    src=qa/rel
    assert src.read_bytes()==(release/src.name).read_bytes(),src
    obj=qa/'.lake/build/lib/lean'/rel.with_suffix('.olean')
    trace=json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace['synthetic'] and any(p==str(src) for p,_ in trace['inputs'])
    artifact,=[name for name in trace['outputs']['o'] if name.endswith('.olean')]
    hit=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'/artifact
    assert hit.samefile(obj) or digest(hit)==digest(obj)
    log='\n'.join(m['message'] for m in trace['log'])
    match=re.search(r"'"+re.escape(theorem)+r"' depends on axioms: \[([^\]]+)\]",log)
    assert match is not None
    axioms=[a.strip() for a in match[1].split(',')]
    assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    imports=json.loads((qa/'.lake/build/ir'/rel.with_suffix('.setup.json')).read_bytes())['importArts']
    inputs={}
    for name in re.findall(r'^(?:public )?import ((?:QatlibOpenQuestions|MUB6Joint)\.[\w.]+)',src.read_text(),re.M):
        path=Path(*name.split('.')).with_suffix('.lean')
        used,=[qa/f for group in imports[name] for f in group if f.endswith('.olean')]
        current=qa/'.lake/build/lib/lean'/path.with_suffix('.olean')
        assert digest(used)==digest(current),name
        delivered=(kit/path if name.startswith('MUB6Joint.') else n/path)
        assert digest(delivered)==digest(qa/path),name
        inputs[name]={'source_sha256':digest(qa/path),'olean_sha256':digest(used)}
    record={'mathlib':mathlib,'scope':scope,'objects':[{
        'module':mod,'source_sha256':digest(src),'olean_sha256':digest(obj),
        'audits':{theorem:axioms},'direct_project_imports':inputs}]}
    if key in d['stages']:
        assert d['stages'][key]==record
    else:
        d['stages'][key]=record
    target=kit/rel
    if target.exists():
        assert target.read_bytes()==src.read_bytes()
    else:
        target.write_bytes(src.read_bytes())
    print(theorem,'verified with',len(inputs),'exact imports')
note.write_text(json.dumps(d,indent=2)+'\n')
