from continue_proofs_dec03 import t,w,build,done
from pathlib import Path
import time,shutil,hashlib,json,tomllib
p=t/'sc175-continuous-source-reconstruction/geometry';new=t/'portable-native-408-graph-source/geometry'
while not done('archive-geometry-both-original-targets'):time.sleep(45)
fc='lakefile.toml'
a=tomllib.loads((p/fc).read_text());b=tomllib.loads((new/fc).read_text())
for doc in [a,b]:
 item=next(x for x in doc['lean_lib'] if x['name']=='KernelAtlasGeometry')
 for k in ['roots','globs']:
  item[k]=[m for m in item[k] if '.ColorCertificate.' not in m and m!='KernelAtlas.X.SC175.RowValues']
assert a==b
pref=Path('kernel_atlas/lean/KernelAtlas/X/SC175')
for f in (new/pref/'ColorCertificate').glob('*.lean'):
 dst=p/pref/'ColorCertificate'/f.name;dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.is_file():assert dst.read_bytes()==f.read_bytes()
 else:shutil.copyfile(f,dst)
for rel in [pref/'RowValues.lean',Path(fc)]:
 tmp=(p/rel).with_suffix('.next');tmp.write_bytes((new/rel).read_bytes());tmp.replace(p/rel)
mod='KernelAtlas.X.SC175.ColorCertificate.Released'
build('archive-native-original-408-graph',p,[mod],10)
d=json.loads((w/'pursuits/mub6/notes/sc175-released-graph.json').read_bytes())
f=Path(*mod.split('.'));o=p/'.lake/build/lib/lean'/f.with_suffix('.olean');tr=json.loads(o.with_suffix('.trace').read_bytes());assert not tr['synthetic']
assert d['theorem'] in '\n'.join(v['message'] for v in tr['log'])
print('Independent native source replay',mod,hashlib.sha256(o.read_bytes()).hexdigest(),flush=True)
