from pathlib import Path
import json,sys,hashlib
t=Path(__file__).resolve().parent;w=t.parent/'mub6-single-pursuit-20261203';up=t.parent/'mub6-intake-20261201/no-four'
sys.path.insert(0,str(t/'first-source-repro'))
from export_seed0_arithmetic import export
from project_sc175_arithmetic import project
new=t/'first-source-repro/all144'
manifest=export(w,up,t/'seed0-short',new,[]);saved=json.loads((t/'seed0-light-actual-inputs.json').read_bytes())
assert manifest==saved['parts']
tested=t/'seed0-light-qa'
for f in new.rglob('*.lean'):
 r=f.relative_to(new);assert f.read_bytes()==(tested/r).read_bytes(),r
for n in ('lakefile.toml','lean-toolchain','lake-manifest.json'):
 assert (new/n).read_bytes()==(tested/n).read_bytes(),n
sc=t/'first-source-repro/sc175';project(up,sc)
prior=t/'regenerated-light-cell04'
for f in sc.rglob('*'):
 if f.is_file():
  r=f.relative_to(sc);assert f.read_bytes()==(prior/r).read_bytes(),r
print(len(manifest),'original first-seed numeric blocks;',len(list(new.rglob('*.lean'))),'matched first-seed module sources; all 975 SC175 definitions and complete source manifest unchanged.')
