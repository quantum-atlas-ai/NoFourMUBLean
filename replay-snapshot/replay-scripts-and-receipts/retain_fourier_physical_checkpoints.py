"""Retain verified physical center and conditional continuation modules."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import t

n=Path(sys.argv[1])
q=t/'group00-geometry-qa'
generated=t/'four-center-rectangles'
prefix='MUB6Joint.PilotBox.'
kit=Path('pursuits/mub6/formalization/joint')
cache=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'
read=lambda f:json.loads(f.read_bytes())
rel=lambda m:Path(*m.split('.')).with_suffix('.lean')
obj=lambda m:q/'.lake/build/lib/lean'/rel(m).with_suffix('.olean')
trace=lambda m:read(obj(m).with_suffix('.trace'))
digest=lambda b:sha256(b).hexdigest()
whitelist={'propext','Classical.choice','Quot.sound'}
mathlib=next(p['rev'] for p in read(q/'lake-manifest.json')['packages'] if p['name']=='mathlib')

spec=[]
for i in (2598,2634):
    spec.append((f'rectangles_{i}',f'fourier-original-rectangles-{i}',prefix+f'Seed{i}',
                 prefix+f'Seed{i}.physical',f'All 36 physical center entries at the original two seed {i} side boxes.'))
for i in (2569,2598,2634):
    spec.append((f'polar_{i}',f'original-physical-phase-gauge-{i}',prefix+f'Gauge{i}',
                 prefix+f'Seed{i}.center_gauge',f'The original seed {i} physical center has a phase lift within horizontal Frobenius distance 2^-18.'))
spec.append(('conditional_continuation','physical-correction-through-actual-germs',
             prefix+'Envelope',prefix+'Envelope.continue_germ',
             'Continue a physical germ over the full published radius conditional on the quantitative analytic estimates.'))
for i in (2346,2569,2598,2634):
    spec.append((f'conditional_continuation_{i}',f'original-germ-quantitative-enclosure-{i}',
                 prefix+f'Envelope{i}',prefix+f'Envelope.seed{i}',
                 f'The original physical center for seed {i} can use the conditional whole-ball continuation.'))
note=n/'pursuits/mub6/notes/fourier-group00-center-enclosures.json'
notes=read(note)
edits={}
selected=[]
for key,exit_key,module,theorem,meaning in spec:
    label=t/f'{exit_key}.exit'
    if key in notes['stages'] or not label.exists() or label.read_text().strip()!='0':
        continue
    source=q/rel(module)
    sha=digest(source.read_bytes())
    assert source.read_bytes()==(generated/source.name).read_bytes()
    tr=trace(module)
    assert not tr['synthetic'] and any(path==str(source) for path,_ in tr['inputs'])
    audit=' '.join(item['message'] for item in tr['log'])
    match=re.search(re.escape(f"'{theorem}' depends on axioms:")+r'\s*\[([^\]]+)\]',audit)
    assert match and set(axioms:=re.findall(r'[\w.]+',match[1]))==whitelist,theorem
    artifact,=[x for x in tr['outputs']['o'] if x.endswith('.olean')]
    assert digest((cache/artifact).read_bytes())==digest(obj(module).read_bytes())
    inputs=read(q/'.lake/build/ir'/rel(module).with_suffix('.setup.json'))['importArts']
    deps={}
    for dep in re.findall(r'^(?:public )?import ((?:MUB6Joint|QatlibOpenQuestions)\.[\w.]+)',source.read_text(),re.M):
        items=[q/x for group in inputs[dep] for x in group if '.olean' in x]
        main,=[x for x in items if x.suffix=='.olean']
        dep_trace=trace(dep)
        assert all(item.name in dep_trace['outputs']['o'] for item in items)
        expected=n/(kit/rel(dep) if dep.startswith('MUB6Joint.') else rel(dep))
        payload=edits[expected] if expected in edits else expected.read_bytes()
        assert payload==(q/rel(dep)).read_bytes(),dep
        deps[dep]={'source_sha256':digest(payload),'olean_sha256':digest(main.read_bytes())}
        for x in items:
            if x.suffix in ('.server','.private'):
                deps[dep][x.suffix[1:]+'_sha256']=digest(x.read_bytes())
    out=n/kit/rel(module)
    assert not out.exists()
    edits[out]=source.read_bytes()
    notes['stages'][key]={'scope':meaning,'mathlib':mathlib,'objects':[{'module':module,'source_sha256':sha,
       'olean_sha256':digest(obj(module).read_bytes()),'audits':{theorem:axioms},'direct_project_imports':deps}]}
    selected.append(key)
assert selected
assert all(f'rectangles_{i}' in notes['stages'] for i in (2346,2569,2598,2634))
has_all_lifts=all(f'polar_{i}' in notes['stages'] for i in (2346,2569,2598,2634))
hand=n/'pursuits/mub6/HANDOVER.md'
s=hand.read_text()
anchor='种子 2569 已完成全部 36 项有理矩形检查，连续物理整球仍待验证。'
if anchor in s:
    s=s.replace(anchor,'四个中心的 36 项复矩阵条目均已通过原有理矩形检查。种子 2569 和 2598 的相位升维也已核验。整球仍待验证。')
if has_all_lifts:
    s=s.replace('种子 2569 和 2598 的相位升维也已核验。','四个中心均有原相位分支上的有界相位升维。')
verified_envelopes=[i for i in (2346,2569,2598,2634) if f'conditional_continuation_{i}' in notes['stages']]
if any(k.startswith('conditional_continuation_') for k in selected):
    anchor='四个实际 Fourier 种子的整球排除、全局覆盖的证书实例化，以及无证书前提的最大元定理仍待核验。'
    assert s.count(anchor)==1
    s=re.sub(r'^种子 [^\n]*原始有向侧根、实际相位和定量中心误差[^\n]*\n\n','',s,flags=re.M)
    ids='、'.join(map(str,verified_envelopes))
    s=s.replace(anchor,f'种子 {ids} 的原始有向侧根、实际相位和定量中心误差已接到原发布闭球的条件修正。定理仍须填入一致 Jacobian、残差、二阶项和切架差四项估计。[具名连续化回执](notes/fourier-group00-center-enclosures.json)\n\n'+anchor)
for path,payload in edits.items():
    path.write_bytes(payload)
note.write_text(json.dumps(notes,indent=2)+'\n')
hand.write_text(s)
print(', '.join(selected))
