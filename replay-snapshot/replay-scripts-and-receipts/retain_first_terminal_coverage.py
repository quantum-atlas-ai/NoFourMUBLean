"""Bind the first physical terminal coverage to its actual catalog and imports."""

from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import done,t

n=Path(sys.argv[1])
sys.path.insert(0,str(n/'pursuits/mub6/experiments'))
from export_stagec_terminal import SOURCE, export

assert done('first-terminal-registered-catalog-and-geometric-consumer')
qa=t/'first-physical-using-shared-arithmetic/oq'
package=qa/'.lake/mub6-joint/work/package'
root=package/'.lake/build'
note=n/'pursuits/mub6/notes/seed0-terminal-geometry-verified.json'
delivered=n/'pursuits/mub6/formalization/joint/MUB6Joint'
archive=t/'first-terminal-catalog-fixed-source.lean'


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


generated=export(0,741,graph=True)
assert generated.encode()==archive.read_bytes()
legacy=generated.removeprefix('module\n\n')
legacy=re.sub(r'^public (import )',r'\1',legacy,flags=re.M)
legacy=legacy.replace('@[expose] public section\n','')
assert legacy==(package/'MUB6Joint/Seed0TerminalCatalog.lean').read_text()
assert (package/'MUB6Joint/FirstTerminal.lean').read_bytes()==(delivered/'FirstTerminal.lean').read_bytes()
source_only=re.findall(r'^def label\d{3} : Label where$',legacy,re.M)
assert len(source_only)==741
assert 'theorem assigned_count : (owners.flatMap (fun p => p.1.bins)).length = 21277' in legacy
assert 'theorem aligned : owners.all agrees = true' in legacy
withheld='Every reported result is over the released terminal catalog and the same physical graph labels.'
assert "if" not in withheld

record={
    'source_upstream':'827b48379bf52fc0272654afe54f682f7eb77036',
    'scope':'Every published retained terminal bin is physically covered by its original graph label with radius below one tenth.',
    'labels':741,'retained_terminal_bins':21277,
    'kernel_toolchain':(package/'lean-toolchain').read_text().strip(),
    'pins':{p['name']:p['rev'] for p in json.loads((package/'lake-manifest.json').read_bytes())['packages'] if p['type']=='git'},
    'catalog_input_sha256':sha(SOURCE),
    'generated_catalog_sha256':sha(archive),
    'module_system':'Legacy module headers for compatibility with the shared arithmetic import.',
    'objects':{},
}
for leaf in ('Seed0TerminalCatalog','FirstTerminal'):
    rel=Path('MUB6Joint')/leaf
    src=package/rel.with_suffix('.lean')
    obj=root/'lib/lean'/rel.with_suffix('.olean')
    trace=json.loads(obj.with_suffix('.trace').read_bytes())
    assert not trace['synthetic'] and any(key==str(src) for key,_ in trace['inputs'])
    artifact,=[key for key in trace['outputs']['o'] if key.endswith('.olean')]
    cache=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts'/artifact
    assert cache.samefile(obj) or sha(cache)==sha(obj)
    setup=json.loads((root/'ir'/rel.with_suffix('.setup.json')).read_bytes())['importArts']
    proofs={}
    for m in re.findall(r'^import (MUB6Joint\.\S+|QatlibOpenQuestions\.\S+)$',src.read_text(),re.M):
        imp,=[package/f for group in setup[m] for f in group if f.endswith('.olean')]
        p=Path(*m.split('.')).with_suffix('.lean')
        actual=(qa/p if m.startswith('QatlibOpenQuestions.') else package/p)
        proofs[m]={'source_sha256':sha(actual),'actual_import_olean_sha256':sha(imp)}
    if leaf=='FirstTerminal':
        known=record['objects']['Seed0TerminalCatalog']['olean_sha256']
        assert proofs['MUB6Joint.Seed0TerminalCatalog']['actual_import_olean_sha256']==known
        declaration='MUB6Joint.FirstTerminal.covered'
        audit=re.search(r"'"+re.escape(declaration)+r"' depends on axioms: \[([^\]]+)\]",
                        '\n'.join(item['message'] for item in trace['log']))
        axioms=[a.strip() for a in audit[1].split(',')]
        assert set(axioms)=={'propext','Classical.choice','Quot.sound'}
        record['theorem']=declaration
        record['axioms']=axioms
    record['objects'][leaf]={'source_sha256':sha(src),'olean_sha256':sha(obj),'direct_dependencies':proofs}
payload=json.dumps(record,indent=2)+'\n'
if note.exists():
    assert note.read_text()==payload
else:
    note.write_text(payload)
print(record['theorem'],record['objects']['FirstTerminal']['olean_sha256'])
