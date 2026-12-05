from pathlib import Path
import hashlib,json,time,tomllib
from continue_proofs_dec03 import t,w,e,done,build
p=t/'sc175-continuous-source-reconstruction/geometry';source=t/'sc175-all-verified-geometry-entry/geometry'
while not done('portable-continuous-dense04'):time.sleep(20)
m='SC175Consumer.Windows33'
r=Path(*m.split('.')).with_suffix('.lean')
for rel in [r,Path('lakefile.toml')]:
    f=p/rel;f.parent.mkdir(parents=True,exist_ok=True)
    if rel.name=='lakefile.toml':
        src=source.joinpath(rel).read_text()
        assert f.read_text()==src.replace('defaultTargets = ["SC175Consumer", "SC175Consumer.Windows33"]','defaultTargets = ["SC175Consumer"]')
    if f.is_file() and rel.name!='lakefile.toml':assert f.read_bytes()==(source/rel).read_bytes()
    else:f.write_bytes((source/rel).read_bytes())
targets=tomllib.loads((p/'lakefile.toml').read_text())['defaultTargets'];assert targets==['SC175Consumer',m]
build('archive-geometry-both-original-targets',p,targets,10)
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
source_receipt=json.loads((w/'pursuits/mub6/notes/sc175-geometric-window-replay.json').read_bytes())
for mod in targets:
    f=Path(*mod.split('.'));obj=p/'.lake/build/lib/lean'/f.with_suffix('.olean');tr=json.loads(obj.with_suffix('.trace').read_bytes());d=source_receipt['windows'][mod]
    assert not tr['synthetic'] and any(d['theorem'] in z['message'] and 'sorryAx' not in z['message'] for z in tr['log'])
    setup=json.loads((p/'.lake/build/ir'/f.with_suffix('.setup.json')).read_bytes())['importArts']
    objs=[p/x for ys in setup[d['arithmetic_module']] for x in ys if x.endswith('.olean')]
    assert len(objs)==1 and sha(objs[0])==d['actual_imported_olean_sha256']
    print(mod,sha(obj),sha(objs[0]),flush=True)
