"""Retain the original four atlas lookups and their checked SC175 exclusions."""
from pathlib import Path
import hashlib
import json
import re

from retain_verified_group00_sources_dec05 import notes, repo, run, successful, white

ws = run/'sc175-upper-four-source-joint'
base = repo/'pursuits/mub6/formalization/joint'
scope = 'MUB6Joint.MixedFourier.SourceTube.'
primary = 'MUB6Joint.Mixed.Group00FromCheckedRoots'
maintained = ('Core', 'SourceRow', 'SourceData', 'SeedWithMethod', 'AffineCertificate', 'Group00FromCheckedRoots')


def rel(mod):
    return Path(*mod.split('.')).with_suffix('.lean')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def object_file(mod):
    return (ws/'.lake/build/lib/lean'/rel(mod)).with_suffix('.olean')


def main():
    assert successful('group00-direct-original-root-exclusions-installed-in-global-atlas')
    staged = {base/rel('MUB6Joint.Mixed.'+n):(ws/rel('MUB6Joint.Mixed.'+n)).read_bytes() for n in maintained}
    source = ws/rel(primary)
    obj = object_file(primary)
    trace_file = obj.with_suffix('.trace')
    trace = json.loads(trace_file.read_bytes())
    assert not trace['synthetic'] and any(Path(p)==source for p,_ in trace['inputs'])
    body = ' '.join('\n'.join(e['message'] for e in trace['log']).split())
    theorems = {scope+n:sorted(white) for n in ('original_affine','atlas_at_pilot','greatest_from_roots')}
    for name in theorems:
        assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in body
    setup = json.loads((ws/'.lake/build/ir'/rel(primary)).with_suffix('.setup.json').read_bytes())['importArts']
    bound = {}
    for dep in re.findall(r'^import (MUB6Joint\.[\w.]+)$',source.read_text(),re.M):
        path = rel(dep)
        value = staged[base/path] if base/path in staged else (base/path).read_bytes()
        assert value == (ws/path).read_bytes(), dep
        asset, = [ws/x for group in setup[dep] for x in group if x.endswith('.olean')]
        bound[dep] = {'source_sha256':digest(ws/path),'olean_sha256':digest(asset)}
    note = notes/'fourier-group00-exclusions-from-root-checks.json'
    record = json.loads(note.read_bytes())
    key = 'MUB6Joint.Mixed.FourPlacedFromRootChecks'
    assert bound[key]['olean_sha256'] == record['modules'][key]['olean_sha256']
    record['atlas_consumer'] = {
        'source_sha256':digest(source),'olean_sha256':digest(obj),'trace_sha256':digest(trace_file),
        'theorems':theorems,'actual_imports':bound,
        'premises':['All original SC175 root checks','The four original matched charts',
                    'Remaining atlas rows and edge ball','Seed and edge boundary covers','Tao orbit exclusion'],
    }
    for p,data in staged.items():
        p.write_bytes(data)
    note.write_text(json.dumps(record,indent=2)+'\n')
    handover = repo/'pursuits/mub6/HANDOVER.md'
    text = handover.read_text()
    old = '实际图谱接入另行核验。'
    new = '同一 Lean 构建已证明 `atlas_at_pilot` 在 2346、2569、2598、2634 读取各自的局部排除，且已核验最大元消费者 `greatest_from_roots`。匹配相位、其余证书与边界覆盖仍是该消费者的前提。'
    assert text.count(old)==1
    handover.write_text(text.replace(old,new,1))
    print(record['atlas_consumer']['theorems'])


if __name__ == '__main__':
    main()
